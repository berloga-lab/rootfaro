#!/usr/bin/env python3
"""
RootFaro Bot-Enricher (v1.65 — Phrase Hours, Parenthesized Address/Directions, Partner-List/Fax Guards, Tasting Spirits Filter & Subpage Diagnostics)
- Visits farm/producer websites from data/countries/*.json (or all_points.json) with strict SSL validation
- Best-effort SSRF protection (blocks private/loopback/link-local/reserved IPs, non-HTTP(S) schemes,
  non-standard ports, and caps redirects at 3 hops, validating every hop; DNS cached per run)
- Detects parked/unconnected domains (Wix, Strato, Sedo), gambling/casino domain hijacks, association
  directories (hides broken/wrong links while keeping the farm), and non-direct-sales sites
  (aggregators/marketplaces, B2B/private-label/online-only without retail, wide retail distribution maps)
- Smart status-based cache TTL: ok=30d, social_redirect=30d, directory=30d, non_direct=30d, parked=14d,
  dead=7d (60d after 3+ consecutive failures), ssl_error=7d, temporary error/timeout=12h
- Multi-country European address & phone extraction (DE/NL/BE/FR/DK/SE/NO/FI/IT/AT/CH/BA/HR/RS/HU/PL/CZ/SK),
  supporting country-prefixed postcodes (DK-9690), spaced postcodes (456 91), Italian `snc`, parenthesized
  country codes `(+39)`, shop-vs-office/legal-HQ prioritization, and multi-location city matching
- Multi-lingual opening hours (Schema.org JSON-LD + DE/NL/EN/FR/DK/SE/NO/FI/IT/ES/PL/CZ/SK/HU/HR/RU),
  including "by appointment" (Etter avtale / efter aftale / nach Vereinbarung), pick-your-own (SJÄLVPLOCK),
  seasonal closures, and protection against online-shop "24/7" & mall management office hours
- Crawls up to 3 best same-domain subpages (hours/schedule, shop/order/delivery, contact/products) when data is missing
- High-throughput networking: shared SSLContext, gzip/deflate compression, smart subpage budget, 90d TTL for complete cards, dirty-only shard writes, and --max-minutes graceful deadline
- CLI options: --limit, --workers, --timeout, --max-minutes, --country, --region, --url, --force, --dry-run
"""

from __future__ import annotations

import argparse
import concurrent.futures
import functools
import html as html_lib
import http.client
import ipaddress
import json
import os
import re
import socket
import ssl
import tempfile
import threading
import time
import zlib
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

from scraper import (
    PICK_YOUR_OWN_RE,
    PRODUCT_RULES,
    clean_url,
    compile_country_product_rules,
    compile_product_rules,
    is_social_or_messenger_url,
    strip_redundant_generic_products,
)

ROOT_DIR = Path(__file__).resolve().parent
DATA_DIR = ROOT_DIR / "data"
ALL_POINTS_FILE = DATA_DIR / "all_points.json"
COUNTRIES_DIR = DATA_DIR / "countries"
CACHE_FILE = DATA_DIR / "enriched_cache.json"
NOTES_CACHE_FILE = DATA_DIR / "notes_i18n_cache.json"
ENRICH_REPORT_FILE = DATA_DIR / "enrichment_report.json"
REPORT_FILE = ROOT_DIR / "REPORT.md"

USER_AGENT = "RootFaro-Bot/1.65 (+https://github.com/berloga-lab/rootfaro)"
BROWSER_USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
DEEPL_LANG_MAP = {
    "en": "EN-GB", "de": "DE", "nl": "NL", "fr": "FR", "ru": "RU", "uk": "UK",
    "it": "IT", "es": "ES", "pl": "PL", "cs": "CS", "sk": "SK", "pt": "PT-PT",
}
DEFAULT_TRANSLATE_LANGS = ("ru", "en", "de", "uk", "nl", "fr")
DEFAULT_TRANSLATE_CHAR_BUDGET = 80_000
MAX_HTML_BYTES = 650_000
MAX_REDIRECTS = 3
MAX_SUBPAGES = 4
DEFAULT_TIMEOUT_SEC = 8
SUBPAGE_TIMEOUT_SEC = 5
SLOW_HOST_THRESHOLD_SEC = 5.0
SLOW_SUBPAGES_SKIPPED_TTL_HOURS = 3 * 24  # 3 days when subpages were skipped due to slow main page
COMPLETE_OK_TTL_HOURS = 90 * 24  # 90 days for already-complete healthy cards
ALLOWED_PORTS = {None, 80, 443}
ORPHAN_PRUNE_DAYS = 90
OSM_STALE_DAYS = 365  # When OSM object was last edited > 1 year ago, website becomes primary source
SITE_PRIMARY_MIN_PRODUCTS = 3  # Minimum website products to treat site catalog as complete without OSM supplement
EXTRACT_VERSION = 23  # Re-enriches ok entries with v1.65 rules (product negations, slow-subpage TTL, SSRF connect check, no-appointment hours bridge, spaced/en-dash phone)

# Differentiated cache TTL (hours) by status
CACHE_TTL_HOURS = {
    "ok": 30 * 24,               # 30 days for healthy sites
    "social_redirect": 30 * 24,  # 30 days for live sites redirecting to social media (link stays visible)
    "directory": 30 * 24,        # 30 days for association/directory map sites (hide wrong link, keep point)
    "non_direct": 30 * 24,       # 30 days for aggregators, B2B-no-retail, pure distribution networks
    "parked": 14 * 24,           # 14 days for parked/for-sale/Wix/gambling-hijacked domains
    "under_construction": 7 * 24,  # 7 days for sites currently being built / coming soon
    "dead": 7 * 24,              # 7 days once confirmed dead (24h after 1st fail; 60d after 3+ fails)
    "ssl_error": 7 * 24,         # 7 days once confirmed broken SSL (24h after 1st fail)
    "error": 12,                 # 12 hours for transient timeouts / 5xx errors
    "blocked_ssrf": 30 * 24,     # 30 days for truly unsafe/internal URLs
}
HIDE_LINK_FAIL_THRESHOLD = 2     # Hide dead/SSL links only after 2 consecutive failures
ERROR_HIDE_THRESHOLD = 3         # Hide persistently unreachable/timing-out links after 3 consecutive errors
FIRST_FAIL_RETRY_TTL_HOURS = 24  # Re-check 1st dead/SSL failure after 24h before hiding
DEAD_BACKOFF_THRESHOLD = 3
DEAD_BACKOFF_TTL_HOURS = 60 * 24

COUNTRY_ACCEPT_LANG = {
    "DE": "de,en;q=0.7",
    "AT": "de-AT,de;q=0.9,en;q=0.6",
    "CH": "de-CH,fr-CH,it-CH,en;q=0.6",
    "LU": "fr-LU,de-LU,lb;q=0.7,en;q=0.5",
    "LI": "de-LI,de;q=0.9,en;q=0.5",
    "NL": "nl,en;q=0.7",
    "BE": "nl-BE,fr-BE,en;q=0.6",
    "FR": "fr,en;q=0.7",
    "MC": "fr,en;q=0.7",
    "AD": "ca,es;q=0.8,fr;q=0.7",
    "GB": "en-GB,en;q=0.9",
    "IE": "en-IE,en;q=0.9",
    "DK": "da,en;q=0.7",
    "SE": "sv,en;q=0.7",
    "NO": "nb,no,nn,en;q=0.7",
    "FI": "fi,sv;q=0.6,en;q=0.6",
    "IS": "is,en;q=0.7",
    "IT": "it,en;q=0.7",
    "SM": "it,en;q=0.7",
    "MT": "en-MT,mt;q=0.8,en;q=0.7",
    "ES": "es,en;q=0.7",
    "PT": "pt,en;q=0.7",
    "PL": "pl,en;q=0.7",
    "CZ": "cs,en;q=0.7",
    "SK": "sk,en;q=0.7",
    "HU": "hu,en;q=0.7",
    "HR": "hr,en;q=0.7",
    "SI": "sl,en;q=0.7",
    "BA": "bs,hr,sr,en;q=0.7",
    "RS": "sr,en;q=0.7",
    "ME": "sr-ME,sr,hr,en;q=0.7",
    "MK": "mk,en;q=0.7",
    "AL": "sq,en;q=0.7",
    "XK": "sq,sr,en;q=0.7",
    "GR": "el,en;q=0.7",
    "CY": "el-CY,el,en;q=0.7",
    "RO": "ro,en;q=0.7",
    "MD": "ro-MD,ro,ru;q=0.7,en;q=0.5",
    "BG": "bg,en;q=0.7",
    "UA": "uk,ru;q=0.7,en;q=0.5",
    "BY": "be,ru;q=0.8,en;q=0.5",
    "EE": "et,en;q=0.7",
    "LV": "lv,en;q=0.7",
    "LT": "lt,en;q=0.7",
}

SKIP_DOMAINS = (
    "facebook.com", "fb.me", "instagram.com", "twitter.com", "x.com", "tiktok.com",
    "youtube.com", "youtu.be", "linkedin.com", "maps.google.", "google.com/maps", "goo.gl",
    "wikipedia.org", "tripadvisor.", "yelp.",
    "t.me", "telegram.me", "telegram.dog", "vk.com", "ok.ru",
    "whatsapp.com", "wa.me", "viber.com", "linktr.ee",
)

# Domain brokers, parking services, and generic TLD profile directories (not real farm websites)
PARKED_DOMAINS = (
    "business.site",
    "profiles.eco", "go.eco", "sedo.com", "sedoparking.com", "dan.com",
    "afternic.com", "hugedomains.com", "bodis.com", "parkingcrew.net",
    "domainmarket.com", "sav.com", "undeveloped.com", "above.com",
    "namebright.com", "epik.com", "domainagents.com",
)

# Known association / multi-farm directory domains (link should be hidden, not scraped as a single farm)
DIRECTORY_DOMAINS = (
    "hmlry.fi",
    # Vending machine manufacturers/suppliers (hide manufacturer link while keeping the real farm vending point)
    "hensing.de",
    "hensing-gmbh.de",
    "regiomat.de",
    "stuewer.de",
    "stüwer.de",
    "brunimat.com",
    "brunimat.ch",
    "brunimat.de",
    "roesler-automaten.de",
    "rösler-automaten.de",
    "sielaff.de",
    "sielaff.com",
    "sandenvendo.eu",
    "sandenvendo.de",
    "milch-automat.de",
    "milchtankstelle.com",
    "df-automaten.de",
    "vendomat.de",
    "automaten-seitz.de",
    "automaten-herzog.de",
    "hofladen-automaten.de",
    "bauernhof-automaten.de",
)

# Sites currently being built / under construction (kept if point has product descriptions, queued for review)
UNDER_CONSTRUCTION_CONTENT_RE = re.compile(
    r"(?:"
    r"hier\s+entsteht\s+(?:in\s+kürze\s+)?(?:eine\s+neue|ein\s+neuer)\s+(?:internet|web)(?:präsenz|seite|site|auftritt)|"
    r"in\s+kürze\s+erwartet\s+sie\s+hier\s+eine\s+neue\s+(?:internet|web)(?:präsenz|seite|site)|"
    r"(?:website|webseite|homepage|internetpräsenz)\s+(?:ist\s+|befindet\s+sich\s+)?(?:im\s+aufbau|in\s+bearbeitung|im\s+umbau)|"
    r"wir\s+arbeiten\s+(?:gerade\s+)?an\s+(?:unserer|einer)\s+neuen\s+(?:website|webseite|homepage|internetpräsenz)|"
    r"(?:a\s+new\s+)?(?:website|site)\s+(?:will\s+be\s+|is\s+)?(?:coming\s+soon|under\s+construction)|"
    r"(?:site|website)\s+(?:en\s+construction|in\s+aanbouw|in\s+costruzione|w\s+budowie|ve\s+výstavbě)|"
    r"сайт\s+(?:находится\s+)?(?:в\s+разработке|на\s+реконструкции|у\s+розробці)"
    r")",
    re.I,
)

UNDER_CONSTRUCTION_HTML_RE = re.compile(
    r"(?:in\s+kürze\s+erwartet\s+sie\s+hier\s+eine\s+neue\s+internetpräsenz|"
    r"a\s+new\s+website\s+will\s+be\s+coming\s+soon|"
    r"strato[\-_]?coming)",
    re.I,
)

RECENTLY_REGISTERED_RE = re.compile(
    r"(?:"
    r"(?:has\s+)?recently\s+(?:been\s+)?registered\s+(?:at|on|with)\s+namecheap|"
    r"недавно\s+был\s+зарегистрирован\s+на\s+namecheap|"
    r"diese\s+domain\s+wurde\s+(?:erfolgreich\s+)?(?:reserviert|registriert)|"
    r"this\s+domain\s+(?:has\s+just\s+been|was\s+recently)\s+registered|"
    r"lander\.namecheap"
    r")",
    re.I,
)

PARKED_CONTENT_RE = re.compile(
    r"(?:"
    r"this\s+domain\s+(?:is\s+for\s+sale|is\s+parked|has\s+expired|is\s+not\s+connected|isn'?t\s+connected)|"
    r"looks\s+like\s+this\s+domain\s+isn'?t\s+connected|"
    r"reconnect\s+your\s+domain|"
    r"этот\s+домен\s+не\s+подключ[её]н\s+к\s+сайту|"
    r"this\s+domain\s+is\s+connected\s+to\s+a\s+website\s+but\s+no\s+site\s+is\s+published|"
    r"buy\s+this\s+domain|domain\s+for\s+sale|"
    r"diese\s+domain\s+(?:steht\s+zum\s+verkauf|ist\s+geparkt|wurde\s+(?:erfolgreich\s+)?(?:reserviert|registriert))|"
    r"domain\s+(?:kaufen|zu\s+verkaufen)|"
    r"domænet\s+er\s+(?:til\s+salg|parkeret)|"
    r"domänen\s+är\s+(?:till\s+salu|parkerad)|"
    r"domaine\s+(?:à\s+vendre|expiré|parké)|"
    r"dominio\s+(?:in\s+vendita|scaduto|parcheggiato)|"
    r"apache2?\s+(?:ubuntu|debian)\s+default\s+page|welcome\s+to\s+nginx!|"
    r"account\s+(?:has\s+been\s+)?suspended|"
    r"profile\s+type\s*[-–]\s*businesses|\d+\s+\.eco\s+profiles?|"
    r"(?:has\s+)?recently\s+(?:been\s+)?registered\s+(?:at|on|with)\s+namecheap|"
    r"недавно\s+был\s+зарегистрирован\s+на\s+namecheap|"
    r"want\s+a\s+domain\s+name\s+like\s+this|find\s+domains\s+up\s+for\s+auction|"
    r"domain\s+has\s+expired|this\s+domain\s+name\s+has\s+expired"
    r")",
    re.I,
)

PARKED_HTML_RE = re.compile(
    r"(?:reconnect\s+your\s+domain\s*\|\s*wix\.com|"
    r"domain\s+not\s+connected.*wix|"
    r"strato[\-_]?(?:park|placeholder)|sedoparking|parkingcrew|"
    r"namecheap\.com|registrar-servers\.com|parkingpage|lander\.namecheap)",
    re.I,
)

# Hijacked expired domains turned into online casino / gambling affiliate sites
GAMBLING_TITLE_RE = re.compile(
    r"(?<![a-zäöüßåæø])(?:online\s+casino(?:er|s)?|nye\s+casinoer|best(?:e)?\s+casino(?:er|s)?|"
    r"casino\s+(?:bonus|anmeldelse|guide|udbetaling|spiele|test)|"
    r"spillemyndigheden|sportsbook|online\s+betting|kasyno\s+online|nettikasino)(?![a-zäöüßåæø])",
    re.I,
)

GAMBLING_STRONG_RE = re.compile(
    r"(?<![a-zäöüßåæø])("
    r"online\s+casino(?:er|s)?|nye\s+casinoer|besøg\s+casino|hent\s+bonus|"
    r"spillemyndigheden|udbetalingstider|spiludvalg|velkomstbonus|indbetalingsbonus|"
    r"free\s*spins?|\d+\s*fs\b|slot\s*machines?|online\s+slots|casino\s+bonus|"
    r"anmeldelse\s+af\s+online\s+casinoer|bookmaker|sportsbook|live\s+roulette|"
    r"blackjack|wager(?:ing)?\s+requirement|spielothek|online[\s\-]?glücksspiel|"
    r"wettanbieter|goksite|nettikasino|kasyno\s+online"
    r")(?![a-zäöüßåæø])",
    re.I,
)

# Association / multi-farm directory pages (e.g., hmlry.fi Finnish Fruit & Berry Growers Association)
DIRECTORY_CONTENT_RE = re.compile(
    r"(?:"
    r"hedelmän-?\s*ja\s+marjanviljelijäin\s+liitto|"
    r"финской\s+ассоциации\s+производителей\s+фруктов\s+и\s+ягод|"
    r"suoramyyntipisteet\s+kartalla|löydä\s+lähin\s+suoramyynti|"
    r"отфильтруйте\s+отображаемые\s+на\s+карте\s+точки|"
    r"под\s+картой\s+вы\s+найд[её]те\s+точки\s+продаж|"
    r"annuaire\s+des\s+producteurs|trouver\s+un\s+producteur\s+près\s+de\s+chez\s+vous|"
    r"find\s+(?:all|nearest)\s+farm\s+shops\s+on\s+the\s+map|"
    # Vending machine manufacturers/suppliers accidentally tagged as website= on OSM vending nodes
    r"(?:führende[rn]?\s+)?(?:anbieter|hersteller)\s+(?:von\s+)?(?:verkaufs|waren|lebensmittel|milch|hof|regio)?automaten|"
    r"automatenhersteller|automatenlösungen|automatenloesungen|automatenkonfigurator|"
    r"(?:verkaufs|waren|milch|hof|regio)automaten\s+(?:kaufen|mieten|leasen|finanzieren|konfigurieren)|"
    r"ihren\s+(?:eigenen\s+)?(?:verkaufs|waren|milch|hof)?automaten\s+(?:kaufen|mieten|leasen|konfigurieren)|"
    r"vending\s+machine\s+(?:manufacturer|supplier|solutions?|for\s+sale|leasing)|"
    r"verkoopautomaten\s+(?:kopen|huren|leasen|fabrikant|leverancier)|"
    r"fabricant\s+de\s+distributeurs?\s+automatiques?|"
    r"produttore\s+di\s+distributori\s+automatici|"
    r"(?:ведущих\s+)?(?:поставщик(?:ов|и)?|производител(?:ь|ей|и))\s+(?:торговых|вендинговых)\s+автоматов"
    r")",
    re.I,
)

# Affirmative signals that a physical on-site shop / cellar / direct sale exists at the farm/producer
HAS_ONSITE_SHOP_RE = re.compile(
    r"(?:"
    r"hofladen|hofverkauf|ab[\s\-]hof|werksverkauf|brauereiverkauf|rampenverkauf|fabriksverkauf|bauernladen|bauernmarkt|bauernstand|direktverkauf\s+(?:ab\s+hof|vor\s+ort|auf\s+dem\s+hof)|"
    r"verkaufsautomat|regiomat|milchtankstelle|selbstpflücke|vinothek|"
    r"boerderijwinkel|hoevewinkel|landwinkel|melktap|verkoop\s+aan\s+huis|zelfpluk|"
    r"boutique\s+à\s+la\s+ferme|magasin\s+(?:à\s+la\s+|de\s+la\s+)?ferme|vente\s+à\s+la\s+ferme|"
    r"retrait\s+(?:à\s+la\s+ferme|dans\s+la\s+boutique\s+à\s+la\s+ferme)|caveau\s+de\s+(?:vente|dégustation)|"
    r"gårdbutik(?:ken)?|gårdbod(?:en)?|stalddørssalg|besøg\s+butikken|butik\s+på\s+(?:gården|brænderiet|vingården)|"
    r"gårdsbutik(?:en)?|självplock|gårdsförsäljning|"
    r"gårdsbutikk(?:en)?|gardsbutikk(?:en)?|gårdsutsalg|selvplukk|"
    r"tilamyymälä|tilapuoti|itsepoiminta|suoramyyntitila|myymälä\s+avoinna|"
    r"vendita\s+diretta\s+(?:in\s+azienda|in\s+cantina|in\s+frantoio)|direttamente\s+in\s+azienda|"
    r"spaccio\s+aziendale|punto\s+vendita\s+aziendale|wine\s+shop|wine\s+store|enoteca\s+aziendale|"
    r"acquistare\s+(?:direttamente\s+)?(?:in\s+azienda|in\s+sede|sul\s+posto|in\s+cantina|in\s+frantoio)|"
    r"приобрести\s+непосредственно\s+на\s+месте|фермерский\s+магазин\s+открыт|"
    r"farm\s+shop|on[\-\s]?site\s+shop|cellar\s+door|pick\s+your\s+own|visit\s+our\s+(?:shop|farm\s+shop)|"
    r"prodej\s+ze\s+dvora|predaj\s+z\s+dvora|sprzedaż\s+bezpośrednia|pincebolt|mintabolt|"
    r"фермерськ\w*\s+лавк\w*|фермерськ\w*\s+магазин|крафтов\w*\s+крамниц\w*|фірмов\w*\s+крамниц\w*|прямий\s+продаж\s+з\s+ферми|"
    r"дегустаційн\w*\s+зал|дегустационн\w*\s+зал|крамниця\s+меду|бджолина\s+лавка|медовий\s+дім|"
    r"vânzare\s+directă|vanzare\s+directa|magazin\s+de\s+fermă|magazin\s+propriu|la\s+poarta\s+fermei|"
    r"prodaja\s+na\s+kućnom\s+pragu|prodaja\s+na\s+kmetiji|talupood|lauku\s+veikals|ūkio\s+parduotuvė"
    r")",
    re.I,
)

# Genuine farm / craft producer identity (excludes generic "Verkaufsautomat" and third-party reselling phrases like "vom Bauern")
REAL_FARM_OR_PRODUCER_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"hofladen|hofverkauf|ab[\s\-]hof|bauernladen|bauernhof|bauernmarkt|hofautomat|milchtankstelle|"
    r"selbstpflücke|direktvermarktung|landwirtschaft\w*|obsthof|gemüsehof|spargelhof|geflügelhof|hühnerhof|milchhof|"
    r"bioland|demeter|naturland|weingut|winzerhof|vinothek|imkerei|käserei|hofmetzgerei|hofbäckerei|brauerei|brennerei|destillerie|"
    r"boerderijwinkel|hoevewinkel|landwinkel|melktap|zelfpluk|kaasboerderij|melkveehouderij|imkerij|brouwerij|"
    r"boutique\s+à\s+la\s+ferme|magasin\s+(?:à\s+la\s+|de\s+la\s+)?ferme|vente\s+à\s+la\s+ferme|exploitation\s+agricole|caveau\s+de\s+(?:vente|dégustation)|"
    r"farm\s+shop|pick\s+your\s+own|winery|brewery|distillery|apiary|"
    r"gårdbutik(?:ken)?|gårdsbutik(?:en)?|gårdsbutikk(?:en)?|gardsbutikk(?:en)?|självplock|tilamyymälä|suoramyyntitila|"
    r"azienda\s+agricola|spaccio\s+aziendale|frantoio|cantina|vendita\s+diretta|"
    r"prodej\s+ze\s+dvora|predaj\s+z\s+dvora|gospodarstwo\s+rolne|pasieka|vinařství|vinárstvo|pivovar|"
    r"фермерськ\w*\s+(?:господарств\w*|лавк\w*)|фермерск\w*\s+(?:хозяйств\w*|лавк\w*)|пасіка|пасека|виноробн\w*|винодельн\w*|сироварн\w*|сыроварн\w*|броварн\w*|пивоварн\w*"
    r")(?![^\W\d_])",
    re.I,
)

# Non-direct / off-format: Commercial 24/7 snack, American candy, soft-drink, vape & cocktail vending kiosks (e.g. Herr Anton, Automatenkiosk, Späti-Automat)
SNACK_KIOSK_STRONG_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"american\s+(?:candy|sweets|snacks?)|amerikanische\w*\s+(?:süß\w*|suess\w*|nasch\w*|candy|snacks?)|"
    r"us[\-\s]+(?:candy|sweets|snacks?|süß\w*|suess\w*|getränke|drinks)|"
    r"automatenkiosk\w*|automaten[\-\s]?späti\w*|automaten[\-\s]?spaeti\w*|24\s*/\s*7[\-\s]?kiosk|kiosk[\-\s]?automat\w*|"
    r"snack[\-\s]?automat\w*|snack[\-\s]?(?:&|und)\s*getränkeautomat\w*|getränke[\-\s]?(?:&|und)\s*snackautomat\w*|"
    r"vape[\-\s]?automat\w*|einweg[\-\s]?vapes?|e[\-\s]?zigaretten?|nikotinbeutel|shisha[\-\s]?tabak|elfbar|"
    r"24\s*/\s*7[\-\s]?(?:mini[\-\s]?markt|mini[\-\s]?market|späti|spaeti|convenience)|"
    r"automaten[\-\s]?(?:store|shop|supermarkt|laden|markt)|smart[\-\s]?kiosk|unmanned\s+(?:kiosk|convenience|mini[\-\s]?market)"
    r")(?![^\W\d_])",
    re.I,
)

SNACK_KIOSK_CUES_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"special\s+snacks?|snacks?|süßigkeiten|suessigkeiten|süßwaren|suesswaren|candy|knabbereien|chips|schokoriegel|"
    r"softdrinks?|erfrischungsgetränke|erfrischungsgetraenke|energydrinks?|energy[\-\s]?drinks?|"
    r"alkoholische\w*\s+(?:mischgetränk\w*|cocktails?|drinks?)|mischgetränke|alkopops?|longdrinks?|"
    r"ausweis\s+erforderlich|altersverifikation|alterskontrolle|altersprüfung|age\s+verification|id\s+required|"
    r"vapes?|tabakwaren|zigaretten|drogerieartikel|hygieneartikel|kondome|"
    r"automaten[\-\s]?standort\w*|aufstellplatz|franchise"
    r")(?![^\W\d_])",
    re.I,
)

# Non-direct sales: 1) Aggregators / marketplaces / partner-store networks (e.g. Secrets de Paysans)
AGGREGATOR_SITE_RE = re.compile(
    r"(?:"
    r"boutiques?\s+partenaires?\s+et\s+vente\s+directe\s+auprès\s+des\s+producteurs|"
    r"(?:canaux\s+de\s+vente|trois\s+canaux)[^.\n]{0,120}(?:boutiques?\s+partenaires?|plateforme\s+en\s+ligne)|"
    r"(?:boutiques?\s+partenaires?)[^.\n]{0,160}(?:plateforme\s+en\s+ligne|auprès\s+des\s+producteurs)|"
    r"plateforme\s+(?:de\s+vente\s+)?en\s+ligne[^.\n]{0,100}(?:producteurs\s+locaux|circuits\s+courts)|"
    r"online\s+marketplace\s+for\s+(?:local\s+)?(?:farmers|producers)"
    r")",
    re.I,
)

# Non-direct sales: 2) Explicit "no retail / online-only / B2B private label" (e.g. Korpiahon Hunaja)
EXPLICIT_NO_RETAIL_RE = re.compile(
    r"(?:"
    r"ei\s+(?:harjoita|tee|ole)\s+(?:vähittäismyyntiä|vähittäiskauppaa|suoramyyntiä|tilamyymälää)|"
    r"vähittäismyynti\s+(?:ainoastaan|vain)\s+verkkokaup|"
    r"не\s+занимается\s+розничной\s+торговлей|"
    r"does\s+not\s+(?:do|engage\s+in|offer|have)\s+(?:any\s+)?retail|"
    r"no\s+retail\s+(?:sales|shop|store|outlet)|"
    r"no\s+(?:farm\s+shop|direct\s+sales\s+on[\-\s]?site|on[\-\s]?site\s+sales)|"
    r"only\s+(?:available\s+)?(?:online|via\s+(?:our\s+)?(?:webshop|online\s+store))|"
    r"wholesale\s+only|b2b\s+only|"
    r"kein(?:en?)?\s+(?:hofladen|direktverkauf|einzelhandel|ladenverkauf|werksverkauf|privatverkauf|verkauf\s+an\s+privat(?:kunden|personen)?)|"
    r"privatverkauf\s+(?:ist\s+)?(?:derzeit\s+|aktuell\s+|momentan\s+)?(?:[^.\n]{0,40})?(?:nicht\s+möglich|ausgeschlossen|eingestellt)|"
    r"(?:direktverkauf|ab[\s\-]hof[\s\-]?verkauf|hofverkauf|verkauf\s+an\s+privat(?:kunden|personen)?|einzelhandel)\s+(?:an\s+privat(?:kunden|personen)?\s+)?(?:[^.\n]{0,60})?(?:einzustellen|eingestellt|beendet|aufgegeben|dauerhaft\s+geschlossen)|"
    r"(?:hofladen|boerderijwinkel|kaasboerderij|melkveehouderij|farm\s+shop|bedrijf|zaak|winkel|betrieb|hof|ферм\w*|лавк\w*|магазин)\s+[^.\n]{0,45}?(?:ist\s+|bleibt\s+|wurde\s+|is\s+|sinds\s+|seit\s+)?(?:dauerhaft\s+geschlossen|für\s+immer\s+geschlossen|permanently\s+closed|definitief\s+gesloten|voorgoed\s+gesloten|gestopt\s+(?:met|sinds|vanaf)|закрыт\w*\s+навсегда|закрит\w*\s+назавжди)|"
    r"(?:(?:kaasboerderij|boerderijwinkel|hofladen|farm\s+shop)\s+[^.\n]{0,35}?)?(?:voorgoed|definitief|permanent)\s+(?:gesloten|geschlossen|closed)|"
    r"(?:stop(?:ped)?|discontinued|ended)\s+(?:direct\s+sales|farm\s+gate\s+sales|selling\s+to\s+private\s+customers)|"
    r"(?:gestopt\s+met|beëindigd)\s+(?:de\s+)?(?:particuliere\s+verkoop|verkoop\s+aan\s+huis|boerderijwinkel)|"
    r"(?:ausschließlich|nur)\s+(?:online|großhandel|b2b|im\s+onlineshop|an\s+(?:gewerbliche\s+kunden|gewerbekunden|wiederverkäufer|fachhandel|händler))|"
    r"(?:trade|business|commercial)\s+customers?\s+only|no\s+private\s+sales|"
    r"geen\s+(?:boerderijwinkel|winkel\s+aan\s+huis|particuliere\s+verkoop|verkoop\s+aan\s+particulieren)|"
    r"uitsluitend\s+aan\s+zakelijke\s+klanten|"
    r"pas\s+de\s+vente\s+(?:sur\s+place|à\s+la\s+ferme|au\s+détail)|"
    r"uniquement\s+(?:en\s+ligne|aux\s+professionnels)|"
    r"nessuna\s+vendita\s+(?:diretta|al\s+dettaglio)|"
    r"ingen\s+(?:gårdbutik|gårdsbutik|gårdsbutikk|detailsalg|butikssalg)|"
    r"kun\s+(?:webshop|online|engros)|endast\s+(?:webbshop|online|grossist)"
    r")",
    re.I,
)

B2B_PRIVATE_LABEL_RE = re.compile(
    r"(?:private\s+label|omilla\s+tuotemerkeillä|под\s+собственными\s+торговыми\s+марками|"
    r"lohnabfüllung|eigenmarken|contract\s+manufacturing|co[\-\s]?packing)",
    re.I,
)

ONLINE_ONLY_CUE_RE = re.compile(
    r"(?:verkkokauppa|suomalainen\s+verkkokauppa|webshop|webbshop|netbutik|online[\-\s]?shop|e[\-\s]?shop|"
    r"интернет[\-\s]?магазин|wholesale|großhandel|b2b)",
    re.I,
)

# Non-direct sales: 3) Wide retail distribution / stockist map without physical farm shop (e.g. Streit-Zagonyi)
DISTRIBUTION_LOCATOR_RE = re.compile(
    r"(?:"
    r"hol\s+kóstolhatom\s+meg|hol\s+kapható|válassz(?:on)?\s+várost|"
    r"где\s+я\s+могу\s+это\s+попробовать|выберите\s+город|"
    r"where\s+to\s+buy|where\s+can\s+i\s+(?:try|buy)\s+it|find\s+a\s+(?:stockist|retailer)|"
    r"waar\s+te\s+koop|verkooppunten|wo\s+kaufen|où\s+acheter|"
    r"verkaufspunkte\s+finden|händlersuche|jälleenmyyjät\s+kartalla|återförsäljare\s+karta"
    r")",
    re.I,
)
SUPERMARKET_RETAIL_ONLY_RE = re.compile(
    r"(?:"
    r"(?:verkrijgbaar|te\s+koop)\s+(?:bij|in)\s+(?:uw\s+|de\s+)?(?:plaatselijke\s+|lokale\s+)?(?:supermarkt|slijterij|delicatessenzaak)|"
    r"(?:erhältlich|zu\s+kaufen)\s+(?:im|in|bei)\s+(?:ihrem\s+|dem\s+)?(?:örtlichen\s+|lokalen\s+)?(?:supermarkt|getränkemarkt|einzelhandel|fachhandel|lebensmittelhandel)|"
    r"available\s+(?:at|in)\s+(?:your\s+)?(?:local\s+)?(?:supermarket|liquor\s+store|bottle\s+shop|grocery\s+store)|"
    r"disponible\s+(?:dans|chez)\s+(?:votre\s+)?(?:supermarché|caviste|grande\s+surface)"
    r")",
    re.I,
)
ECOMM_SHIPPING_CUES_RE = re.compile(
    r"(?:"
    r"free\s+shipping\s+(?:on\s+orders|over|above|from)|"
    r"gratis\s+verzending\s+(?:vanaf|boven|bij)|"
    r"(?:kostenloser|versandkostenfreier?)\s+versand\s+(?:ab|bei)|"
    r"livraison\s+(?:gratuite|offerte)\s+(?:dès|à\s+partir)|"
    r"orders?\s+(?:are\s+)?processed\s+(?:within|in)\s+\d+\s+(?:working|business)\s+days?|"
    r"bestellingen\s+worden\s+binnen\s+\d+\s+werkdagen|"
    r"(?:we\s+ship|wij\s+verzenden)\s+(?:our\s+products\s+)?(?:across|throughout|within|door\s+heel)\s+(?:the\s+)?(?:netherlands|nederland|germany|deutschland|europe|europa|uk|france|belgium|belgië)|"
    r"shipping\s+is\s+free\s+for\s+orders\s+(?:over|above)"
    r")",
    re.I,
)
DISTRIBUTION_MAP_HTML_RE = re.compile(
    r"(?:leaflet|markercluster|store[\-_]?locator|stockist[\-_]?map|dealer[\-_]?locator|"
    r"L\.marker\s*\(|google\.maps\.Marker)",
    re.I,
)

# Pan-European Soft-404 detection (pages returning HTTP 200 with "Page not found" content)
SOFT_404_TITLE_RE = re.compile(
    r"(?:"
    r"\b404\b|error\s*404|fehler\s*404|fout\s*404|erreur\s*404|errore\s*404|erro\s*404|chyba\s*404|błąd\s*404|"
    r"eroare\s*404|greška\s*404|помилка\s*404|ошибка\s*404|грешка\s*404|"
    r"page\s+not\s+found|seite\s+nicht\s+gefunden|pagina\s+niet\s+gevonden|"
    r"page\s+(?:introuvable|non\s+trouvée)|pagina\s+non\s+trovata|página\s+(?:no\s+encontrada|não\s+encontrada)|"
    r"nie\s+znaleziono\s+strony|stránka\s+(?:nenalezena|nebola\s+nájdená)|"
    r"pagina\s+nu\s+a\s+fost\s+g[ăa]sit[ăa]|az\s+oldal\s+nem\s+található|"
    r"stranica\s+nije\s+pronađena|stran\s+ni\s+bila\s+najdena|"
    r"siden\s+(?:blev|ble)\s+ikke\s+fundet|siden\s+ble\s+ikke\s+funnet|sidan\s+kunde\s+inte\s+hittas|sivua\s+ei\s+löytynyt|"
    r"lehte\s+ei\s+leitud|lapa\s+nav\s+atrasta|puslapis\s+nerastas|η\s+σελίδα\s+δεν\s+βρέθηκε|síða\s+fannst\s+ekki|"
    r"сторінк[ау]\s+не\s+знайден[ао]|страниц[ау]\s+не\s+найден[ао]|страницата\s+не\s+е\s+намерена"
    r")",
    re.I,
)

SOFT_404_BODY_RE = re.compile(
    r"(?:"
    r"сторінк[ау]\s+не\s+знайден[ао]|схоже\s+на\s+те,?\s+що\s+тут\s+нічого\s+не\s+було\s+знайдено|нічого\s+не\s+знайдено|"
    r"страниц[ау]\s+не\s+найден[ао]|ничего\s+не\s+найдено|страницата\s+не\s+е\s+намерена|"
    r"page\s+(?:not\s+found|cannot\s+be\s+found|doesn['’]t\s+exist)|nothing\s+was\s+found|"
    r"the\s+requested\s+url\s+was\s+not\s+found\s+on\s+this\s+server|"
    r"seite\s+(?:nicht\s+gefunden|existiert\s+nicht)|pagina\s+niet\s+gevonden|"
    r"page\s+(?:introuvable|non\s+trouvée)|pagina\s+non\s+trovata|página\s+(?:no\s+encontrada|não\s+encontrada)|"
    r"nie\s+znaleziono\s+strony|stránka\s+(?:nenalezena|nebola\s+nájdená)|"
    r"pagina\s+nu\s+a\s+fost\s+g[ăa]sit[ăa]|az\s+oldal\s+nem\s+található|"
    r"stranica\s+nije\s+pronađena|stran\s+ni\s+bila\s+najdena|"
    r"siden\s+(?:blev|ble)\s+ikke\s+(?:fundet|funnet)|sidan\s+kunde\s+inte\s+hittas|sivua\s+ei\s+löytynyt"
    r")",
    re.I,
)

# Non-direct sales: 4) Agrochemistry, mineral fertilizers, pesticides, farm machinery & corporate B2B (e.g. Galnaftohim)
AGROCHEM_STRONG_RE = re.compile(
    r"(?<![^\W\d_])("
    r"мінеральні\s+добрива|минеральные\s+удобрения|агрохімі[яї]|агрохими[яи]|нафтохім|нефтехим|"
    r"засоби\s+захисту\s+рослин|средства\s+защиты\s+растений|селітра|карбамід|нітроамофоска|"
    r"гербіцид\w*|фунгіцид\w*|інсектицид\w*|гербицид\w*|фунгицид\w*|инсектицид\w*|"
    r"сільгосптехнік\w*|сельхозтехник\w*|інформація\s+для\s+акціонерів|приватне\s+акціонерне\s+товариство|"
    r"pflanzenschutzmittel|düngemittel|mineral(?:dünger|ischer\s+dünger)|landmaschinen|herbizid\w*|fungizid\w*|insektizid\w*|"
    r"produits\s+phytosanitaires|engrais\s+minéraux|matériel\s+agricole|"
    r"îngrășăminte\s+chimice|ingrasaminte\s+chimice|produse\s+fitosanitare|utilaje\s+agricole|pesticide|"
    r"nawozy\s+mineralne|środki\s+ochrony\s+roślin|maszyny\s+rolnicze|"
    r"minerální\s+hnojiva|ochrana\s+rostlin|zemědělská\s+technika|poľnohospodárska\s+technika|"
    r"műtrágya|növényvédő\s+szer|mezőgazdasági\s+gép|"
    r"umjetna\s+gnojiva|zaštita\s+bilja|poljoprivredna\s+mehanizacija|"
    r"concimi\s+minerali|fitofarmaci|macchine\s+agricole|"
    r"fertilizantes\s+minerales|productos\s+fitosanitarios|maquinaria\s+agrícola|"
    r"mineral\s+fertilizers?|crop\s+protection\s+products?|agrochemicals?|agricultural\s+machinery|"
    r"växtskyddsmedel|handelsgödsel|lannoitteet|kasvinsuojeluaineet|väetised|mēslojums|trąšos|λιπάσματα|φυτοφάρμακα"
    r")(?![^\W\d_])",
    re.I,
)

# Non-direct sales: 5) Pure Hotel / SPA / Resort / Entertainment complex without on-site farm shop (e.g. Publo)
HOTEL_SPA_COMPLEX_RE = re.compile(
    r"(?:"
    r"готельно[\s\-]+розважальн\w*|готельно[\s\-]+ресторанн\w*|готель\s+та\s+(?:spa|спа)|отельно[\s\-]+развлекательн\w*|отель\s+и\s+(?:spa|спа)|"
    r"spa[\s\-]+(?:hotel|центр|center|resort|комплекс)|спа[\s\-]+(?:отель|готель|центр|комплекс)|"
    r"hotel\s*(?:&|and|und|en|et|e|i|și|si|ta)\s*(?:spa|wellness|resort)|"
    r"wellness[\s\-]?hotel|resort\s*(?:&|and)\s*spa|complex\s+hotelier|hotel\s+cu\s+spa|"
    r"kylpylähotelli|gyógyszálló|termál\s+hotel|база\s+(?:відпочинку|отдыха)|відпочинковий\s+комплекс|"
    r"заміськ\w*\s+комплекс|загородн\w*\s+комплекс|лазн[яі]\s+(?:та|і|и)\s+чан\w*|бан[яи]\s+(?:и|та|і)\s+(?:саун\w*|чан\w*|домик\w*|котедж\w*)|"
    r"оренда\s+(?:будиночків|котеджів)|аренда\s+(?:домиков|коттеджей)|будиночк\w*\s+для\s+відпочинку|домик\w*\s+для\s+отдыха"
    r")",
    re.I,
)

ROOM_BOOKING_RE = re.compile(
    r"(?:"
    r"бронювання\s+(?:номерів|будиночків|котеджів|бані|лазні|сауни)|забронировать\s+(?:номер|домик|коттедж|баню|сауну)|"
    r"номери\s+та\s+ціни|номера\s+и\s+цены|оренда\s+(?:будиночк\w*|котедж\w*|сауни|бані|лазні)|аренда\s+(?:домик\w*|коттедж\w*|сауны|бани)|"
    r"book\s+a\s+room|rooms?\s*(?:&|and)\s*rates|zimmer\s+buchen|kamer\s+boeken|"
    r"réserver\s+une\s+chambre|prenota\s+una\s+camera|rezervare\s+camere|"
    r"rezerwacja\s+pokoi|rezervace\s+pokoje|szobafoglalás|rezervacija\s+soba"
    r")",
    re.I,
)

BATHHOUSE_LEISURE_CUE_RE = re.compile(
    r"(?<![^\W\d_])(?:баня|банька|лазня|сауна|sauna|чан(?:и|ы)?|котедж\w*|коттедж\w*|будиночк\w*|домик\w*|басейн|бассейн|альтанк\w*|беседк\w*)(?![^\W\d_])",
    re.I,
)

CAMPING_CORE_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"camping|campingplatz|campeggio|agricampeggio|glamping|"
    r"holiday\s+park|ferienpark|vakantiepark|villaggio\s+turistico|"
    r"кемпинг\w*|глэмпинг\w*|кемпінг\w*|глемпінг\w*"
    r")(?![^\W\d_])",
    re.I,
)

CAMPING_LODGING_EXTRA_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"glamping|tende\s+glamping|safari\s*tents?|safaritent\w*|lodge\s*tents?|"
    r"area\s+(?:sosta\s+)?camper|sosta\s+camper|camper\s+parking|camperplaats|wohnmobilstellpl[aä]tz\w*|aire\s+de\s+camping[\-\s]?car|"
    r"appartamenti|apartments?|ferienwohnung\w*|vakantiehuis\w*|bungalows?|mobilhomes?|case\s+mobili|piazzole|"
    r"prezzi\s*(?:\+|e|&)\s*prenotaz\w*|prenota\s+ora|book\s+your\s+stay|tarifs?\s*(?:&|et)\s*r[eé]servation|"
    r"апартамент\w*|парковка\s+для\s+кемперов|палатки\s+для\s+глэмпинга"
    r")(?![^\W\d_])",
    re.I,
)

AGGREGATOR_DELIVERY_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"glovo|bolt\s+food|uber\s+eats|wolt|lieferando|just\s+eat|deliveroo|zakaz\.ua|"
    r"завантажуй(?:те)?\s+(?:наш\s+)?додаток|скачай(?:те)?\s+(?:наше\s+)?приложение|"
    r"замовляй(?:те)?\s+(?:у|в)\s+(?:glovo|додатку|застосунку)|заказывай(?:те)?\s+в\s+(?:glovo|приложении)|"
    r"мобільн\w*\s+(?:додаток|застосунок)|мобильн\w*\s+приложение"
    r")(?![^\W\d_])",
    re.I,
)

RETAIL_CHAIN_RE = re.compile(
    r"(?:"
    r"мережа\s+(?:магазинів|крамниць|пивних|маркетів|фірмових)|сеть\s+(?:магазинов|пивных|маркетов|фирменных)|"
    r"фірмова\s+мережа|фирменная\s+сеть|наші\s+магазини|наши\s+магазины|карта\s+магазинів|карта\s+магазинов|"
    r"франшиза|franchise|filialnetz|unsere\s+filialen|our\s+stores|our\s+shops|nos\s+magasins|onze\s+winkels|i\s+nostri\s+negozi"
    r")",
    re.I,
)

# Beekeeping equipment / supply retailers (e.g. Medok, Imkereibedarf)
BEEKEEPING_EQUIPMENT_RE = re.compile(
    r"(?:"
    r"інвентар\s+для\s+бджоляр\w*|товари\s+для\s+бджоляр\w*|інвентар\s+для\s+пасік\w*|бджолоінвентар\w*|"
    r"инвентарь\s+для\s+пчеловод\w*|товары\s+для\s+пчеловод\w*|пчелоинвентар\w*|вс[её]\s+для\s+пасік\w*|вс[её]\s+для\s+пасек\w*|"
    r"imkereibedarf|bienenbedarf|imkerbedarf|beekeeping\s+(?:equipment|supplies)|"
    r"sprzęt\s+pszczelarski|včelařské\s+potřeby|včelárske\s+potreby|"
    r"matériel\s+d['’]apiculture|echipament\s+apicol|attrezzature\s+apicoltura|méhészeti\s+eszközök|imkerartikelen"
    r")",
    re.I,
)

# Corporate industrial factory cues (e.g. Zibert / Obolon: HR dept, foreign trade dept, producer hotline, ISO 22000)
CORPORATE_FACTORY_CUE_RE = re.compile(
    r"(?:"
    r"відділ\s+кадрів|отдел\s+кадров|personalabteilung|hr\s+department|human\s+resources\s+department|"
    r"відділ\s+зовнішньо[\-\s]?економічн\w*|отдел\s+внешнеэкономическ\w*|export\s+department|foreign\s+trade\s+department|"
    r"гаряча\s+лінія\s*\(телефон\s+виробників\)|гаряча\s+лінія|горячая\s+линия|consumer\s+hotline|"
    r"інформація\s+для\s+акціонерів|информация\s+для\s+акционеров|investor\s+relations|"
    r"iso\s*22000(?::\d{4})?|fssc\s*22000|iso\s*9001(?::\d{4})?"
    r")",
    re.I,
)
CORPORATE_HOLDING_EMAIL_RE = re.compile(
    r"@(?:obolon\.ua|carlsberg\.[a-z]{2,}|heineken\.[a-z]{2,}|ab-?inbev\.[a-z]{2,}|efes[a-z]*\.[a-z]{2,})",
    re.I,
)
MULTI_CITY_STORE_RE = re.compile(
    r"(?:магазин(?:и)?\s+(?:«[^»]{1,30}»\s+)?(?:у|в)\s+[А-ЯЁІЇЄҐ][а-яёіїєґ\-']{2,24}|"
    r"store\s+in\s+[A-Z][a-z\-']{2,24}|filiale\s+in\s+[A-ZÄÖÜ][a-zäöüß\-']{2,24})",
    re.U | re.I,
)
MULTI_VENUE_TAPROOM_RE = re.compile(
    r"(?<![^\W\d_])(?:taproom|craft\s+mission|beer\s+theatre|театр\s+пива|тапрум|фірмов\w*\s+бар\w*)(?![^\W\d_])",
    re.I,
)
CHAIN_ECOMM_CUES_RE = re.compile(
    r"(?:доставка\s+та\s+оплата|доставка\s+и\s+оплата|гарантії\s+та\s+повернення|гарантия\s+и\s+возврат|"
    r"співпраця|сотрудничество|лікувальна\s+косметика|лечебная\s+косметика)",
    re.I,
)

# Off-topic industry / hijacked-domain profile mismatch (e.g. billiards factory, auto parts, real estate) with zero food/drink cues
OFFTOPIC_INDUSTRY_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"бильярдн\w*\s+издел\w*|бильярдн\w*\s+стол\w*|більярдн\w*\s+вироб\w*|billiard\s+tables?|mese\s+de\s+biliard|"
    r"автозапчаст\w*|шиномонтаж|недвижимост\w*|нерухоміст\w*|микрозайм\w*|мікрокредит\w*|криптовалют\w*"
    r")(?![^\W\d_])",
    re.I,
)

FOOD_OR_DRINK_PROFILE_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"вино|винороб\w*|винодель\w*|бровар\w*|пиво|дивин|дівін|divin|vinars|cognac|коньяк|лик[её]р|лікер|lichior|distilat\w*|"
    r"м[её]д|пасік\w*|пасек\w*|сир|сыр|молок\w*|яйц\w*|м'?яс\w*|овоч\w*|овощ\w*|фрукт\w*|ферм\w*|"
    r"farm|hof|boerderij|ferme|cantina|winery|brewery|distillery|honey|cheese|milk|eggs|wine|beer|spirits|cider|juice|"
    r"vinărie|cramă|bere|miere|brânz[ăa]|lapte|ouă|legume|fructe"
    r")(?![^\W\d_])",
    re.I,
)

# Direct bottle/product shop or shopping cart cues on winery/producer sites (used to soften takeaway warning)
SITE_SHOP_OR_CART_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"корзина|кошик|coș(?:\s+de\s+cumpărături)?|warenkorb|winkelwagen|panier|carrello|shopping\s+cart|"
    r"wine\s+shop|wine\s+store|e[\-\s]?shop|online[\-\s]?shop|webshop|"
    r"інтернет[\-\s]?магазин|интернет[\-\s]?магазин|онлайн[\-\s]?магазин|magazin\s+online|"
    r"купить\s+вино|купити\s+вино|cumpără\s+vin|купити\s+онлайн|купить\s+онлайн"
    r")(?![^\W\d_])",
    re.I,
)

# Hospitality caution on genuine wineries/breweries that also operate a restaurant & hotel (e.g. Vinaria Poiana)
SITE_HOSPITALITY_CAUTION_RE = re.compile(
    r"(?<![^\W\d_])(?:ресторан|отель|готель|restaurant|hotel|pensiune|restoran|étterem|restauracja|restaurace|taverna)(?![^\W\d_])",
    re.I,
)

# Non-direct sales: 6) Industrial breweries / mass-market alcohol e-commerce with nationwide delivery (e.g. Uman Pivo)
NATIONWIDE_DELIVERY_RE = re.compile(
    r"(?:"
    r"доставка\s+по\s+(?:всій\s+)?україн[іи]|доставка\s+по\s+(?:всей\s+)?(?:украине|россии)|"
    r"nationwide\s+delivery|deutschlandweiter?\s+versand|livrare\s+(?:în|in)\s+toat[ăa]\s+[țt]ara|"
    r"dostawa\s+na\s+terenie\s+całej\s+polski|doručení\s+po\s+celé\s+čr|doručenie\s+po\s+celom\s+slovensku|"
    r"livraison\s+dans\s+toute\s+la\s+france|spedizione\s+in\s+tutta\s+italia|envío\s+a\s+toda\s+españa|"
    r"levering\s+i\s+hele\s+danmark|leverans\s+i\s+hela\s+sverige|toimitus\s+koko\s+suomeen|"
    r"országos\s+kiszállítás|dostava\s+po\s+cijeloj\s+hrvatskoj|verzending\s+door\s+heel\s+nederland|"
    r"доставка\s+в\s+цяла\s+българия"
    r")",
    re.I,
)

_LARGE_DISTRIBUTOR_COUNT_RE = re.compile(
    r"(?<!\d)(\d{2,4})\s*\+?\s*(?:\n\s*)?"
    r"(?:партнер\w*|партн[её]р\w*|дистриб['’]?ютор\w*|дистрибутор\w*|"
    r"parteneri(?:\s+[șs]i\s+distribuitori)?|distribuitori|"
    r"distributors?|partners?(?:\s+and\s+distributors?)?|"
    r"handelspartner|vertriebspartner|dystrybutor\w*|stockists?|retailers?)",
    re.I,
)
_PARTNERS_AND_DISTRIBUTORS_RE = re.compile(
    r"(?:партн[её]р\w*\s+(?:и|та|і)\s+дистриб['’]?ют\w*|"
    r"партнер\w*\s+(?:и|та|і)\s+дистрибутор\w*|"
    r"parteneri\s+[șs]i\s+distribuitori|partners?\s+and\s+distributors?|"
    r"partner\s+und\s+distributoren|partnerzy\s+i\s+dystrybutorzy)",
    re.I,
)
_EXPORT_BEYOND_BORDERS_RE = re.compile(
    r"(?:виходить\s+за\s+межі\s+країни|выходит\s+за\s+пределы\s+страны|"
    r"depășește\s+granițele\s+țării|depaseste\s+granitele\s+tarii|"
    r"export\s+(?:to|in)\s+\d+\+?\s+countr|worldwide\s+export)",
    re.I,
)

MASS_ALCOHOL_BRAND_RE = re.compile(
    r"(?:"
    r"пивна\s+компанія|пивная\s+компания|пивзавод|пивоварний\s+завод|пивоваренный\s+завод|"
    r"beer\s*box|желейки|18\+|алкогольний\s+інтернет[\-\s]?магазин|мережа\s+магазинів|сеть\s+магазинов|"
    r"großbrauerei|industrial\s+brewery|fabrică\s+de\s+bere|browar\s+przemysłowy|průmyslový\s+pivovar|"
    r"національна\s+дистрибуція|дистриб['’]?ютор\w*"
    r")",
    re.I,
)

PAYMENT_SITE_RULES = {
    "card": [
        "ec-karte", "ec karte", "kartenzahlung", "girocard", "kreditkarte",
        "kontaktlos", "bargeldlos", "contactless", "cashless", "sans contact",
        "безналичная оплата", "безготівкова оплата",
        "pinnen", "pinbetaling", "pinautomaat", "bancontact",
        "maestro", "mastercard", "visa", "bancomat", "carta di credito", "carte bancaire",
        "karta płatnicza", "płatność kartą", "platba kartou", "kartou", "tarjeta",
        "multibanco", "dankort", "kortbetaling", "kortbetalning", "korttimaksu",
        "bankkártya", "karticom", "plačilo s kartico", "plata cu cardul",
        "оплата карткою", "оплата картой", "kaardimakse",
    ],
    "cash": [
        "barzahlung", "bargeld", "nur bar", "contant", "cash only", "munten", "muntgeld",
        "kleingeld", "münzen", "muenzen", "contanti", "espèces", "gotówka", "hotovost",
        "hotovosť", "efectivo", "dinheiro", "kontant", "kontanter", "käteinen", "készpénz",
        "gotovina", "numerar", "готівка", "наличные", "sularaha",
    ],
    "mobile": [
        "apple pay", "google pay", "g pay", "twint", "payconiq", "tikkie",
        "swish", "vipps", "mobilepay", "mb way", "bizum",
    ],
    "honesty_box": [
        "vertrauenskasse", "kasse des vertrauens", "honesty box",
        "geldkistje", "zelfbedieningskassa",
    ],
}

# "Wir akzeptieren auch Kartenzahlung" -> implies cash is accepted alongside card unless cashless is stated
ALSO_CARD_RE = re.compile(
    r"(?:(?:akzeptieren|nehmen|bieten|bezahlen|zahlen|betalen|accept)\s+(?:auch|ook|also|également)\s+[^.!?\n]{0,30}(?:karte|ec|pin|card|carte)"
    r"|(?:auch|ook|also|également)\s+(?:mit\s+|met\s+|per\s+)?(?:karte|ec-?karte|kartenzahlung|girocard|pin|pinnen|card|bankkarte))",
    re.I,
)
CARD_ONLY_RE = re.compile(
    r"(?:nur\s+(?:karte|kartenzahlung|ec|bargeldlos)|bargeldlos|alleen\s+pin(?:nen)?|card\s+only|cashless|"
    r"kein\s+bargeld|keine\s+barzahlung|geen\s+contant|sans\s+espèces)",
    re.I,
)
HTML_MOBILE_PAY_RE = re.compile(
    r'(?:alt|title|aria-label)\s*=\s*["\'][^"\']*(?:apple[\s\-_]?pay|google[\s\-_]?pay|g[\s\-_]?pay|twint|payconiq|mobilepay|swish|vipps)[^"\']*["\']',
    re.I,
)

GMO_FREE_RE = re.compile(
    r"(?<![a-zäöüßåæø])(?:ohne\s+gentechnik|gentechnikfrei|non[\s\-]?gmo|gmo[\s\-]?vrij|zonder\s+gmo|sans\s+ogm)(?![a-zäöüßåæø])",
    re.I,
)
HTML_GMO_FREE_RE = re.compile(r"ohne[\s\-_]?gentechnik|gentechnikfrei", re.I)

SITE_TASTING_RE = re.compile(
    r"(?<![^\W\d_])(?:proeverij(?:en)?|verkostung(?:en)?|verköstigung(?:en)?|probieraktion(?:en)?|kostprobe(?:n)?|weinprobe(?:n)?|bierprobe(?:n)?|"
    r"dégustation(?:s)?|degustazion[ei]|tasting(?:s)?|vinsmagning|ølsmagning|provsmakning|borkóstoló|"
    r"degustacij\w*|degustacj\w*|degustar[ei]\w*|ochutnávk\w*|ochutnavk\w*|"
    r"дегустац\w*|дегустаці\w*)(?![^\W\d_])",
    re.I,
)
SITE_TOURS_RE = re.compile(
    r"(?<![^\W\d_])(?:rondleiding(?:en)?|hofführung(?:en)?|bauernhofführung(?:en)?|"
    r"betriebsführung(?:en)?|weinbergsführung(?:en)?|kellerführung(?:en)?|kellereiführung(?:en)?|"
    r"farm\s+tours?|winery\s+tours?|cellar\s+tours?|visite\s+de\s+la\s+ferme|visite\s+de\s+la\s+cave|"
    r"visita\s+guidata|rundvisning|obilaz\w*\s+(?:[^\W\d_]+\s+)?(?:podrum\w*|vinarij\w*|imanja|farme)|"
    r"экскурси\w*|екскурсі\w*|prohlídk\w*|prehliadk\w*|zwiedzani\w*|tur\s+ghidat)(?![^\W\d_])",
    re.I,
)
SITE_WORKSHOPS_RE = re.compile(
    r"(?<![a-zäöüßåæø])(?:workshops?|bauernhofpädagogik|lernort\s+bauernhof|hofkurse?|kinderkurse?|kursangebote?)(?![a-zäöüßåæø])",
    re.I,
)
SITE_CAFE_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"hofcaf[eé]|bauerncaf[eé]|bauernkaffee|boerderijcaf[eé]|kaffeestube|kaffeegarten|kaffeehaus|"
    r"farm\s+caf[eé]|caf[eé]\s+(?:à\s+la\s+ferme|am\s+hof|auf\s+dem\s+hof|im\s+hof)|"
    r"kaffee\s*(?:&|und|\+)\s*(?:[^\W\d_\-]+\s+){0,2}(?:kuchen|torten?|gebäck|gebaeck|waffeln?)|"
    r"(?:kuchen|torten?|gebäck|gebaeck|waffeln?)\s*(?:&|und|\+)\s*(?:[^\W\d_\-]+\s+){0,2}kaffee|"
    r"koffie\s*(?:&|en|\+)\s*(?:[^\W\d_\-]+\s+){0,2}(?:gebak|taart|vlaai|appelgebak)|"
    r"coffee\s*(?:&|and|\+)\s*(?:[^\W\d_\-]+\s+){0,2}(?:cakes?|pastr(?:y|ies)|scones)|"
    r"caf[eé]\s*(?:&|et|\+)\s*(?:[^\W\d_\-]+\s+){0,2}(?:gâteaux?|pâtisseries?|tartes?)|"
    r"кофе\s+и\s+(?:[^\W\d_\-]+\s+){0,2}(?:выпечк\w*|пирог\w*|торт\w*)|"
    r"кав[аиу]\s+(?:та|і)\s+(?:[^\W\d_\-]+\s+){0,2}випічк\w*"
    r")(?![^\W\d_])",
    re.I,
)
SITE_PLAYGROUND_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"spielplatz|kinderspielplatz|hofspielplatz|spielecke|spielbereich|spielscheune|spielwiese|"
    r"strohburg|sandkasten|sandkiste|klettergerüst|klettergeruest|trettraktor(?:en)?|kindertraktor(?:en)?|"
    r"hüpfburg|huepfburg|matschküche|matschkueche|"
    r"(?:kinder|kids)[^.\n]{0,55}(?:schaukel\w*|rutsch\w*|buddel\w*|sandkasten|trettraktor\w*)|"
    r"speeltuin|speelweide|speelhoek|zandbak|traptrekker\w*|"
    r"playground|play\s+area|children['’]?s?\s+play|play\s+barn|sandpit|"
    r"aire\s+de\s+jeux|espace\s+jeux|jeux\s+pour\s+enfants|"
    r"area\s+giochi|parco\s+giochi|spazio\s+bimbi|"
    r"zona\s+infantil|parque\s+infantil|área\s+infantil|"
    r"plac\s+zabaw|kącik\s+dla\s+dzieci|dětské\s+hřiště|detské\s+ihrisko|játszótér|"
    r"dječje\s+igralište|dečije\s+igralište|loc\s+de\s+joacă|"
    r"детск\w*\s+площадк\w*|дитяч\w*\s+майданчик\w*|"
    r"качел\w*[^.\n]{0,55}(?:песок|песк|трактор\w*)|педальн\w*\s+трактор\w*"
    r")(?![^\W\d_])",
    re.I,
)
SITE_ANIMALS_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"streichelzoo|streicheltiere|streichelgehege|kinderbauernhof|schau[\-\s]?bauernhof|freigehege|tiergehege|"
    r"tiere\s+(?:im\s+freigehege|zum\s+(?:anfassen|streicheln|füttern|beobachten)|hautnah\s+erleben|beobachten)|"
    r"hoftiere\s+(?:besuchen|streicheln|füttern|beobachten|erleben|kennenlernen)|"
    r"kinderboerderij|knuffelweide|dieren\s+(?:aaien|voeren|knuffelen|bekijken)|"
    r"petting\s+zoo|petting\s+farm|meet\s+the\s+animals|feed\s+the\s+animals|"
    r"ferme\s+pédagogique|caresser\s+les\s+animaux|fattoria\s+didattica|mini[\-\s]?zoo|"
    r"мини[\-\s]?зоопарк|контактн\w*\s+зоопарк|животн\w*\s+в\s+открыт\w*\s+вольер\w*"
    r")(?![^\W\d_])",
    re.I,
)
SITE_PARKING_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"(?:kunden|hof|gäste|gaeste|besucher)parkpl[aä]tz(?:e|en)?|"
    r"parkpl[aä]tz(?:e|en)?\s+(?:direkt\s+)?(?:am|auf\s+dem|vor\s+dem|beim)\s+(?:hof|laden|haus|geschäft|markt)|"
    r"(?:kostenlos\w*|gratis|ausreichend|genügend|bequem\w*)\s+parkpl[aä]tz(?:e|en)?|"
    r"(?:bequem\w*|kostenlos\w*|gratis|direkt\w*)\s+parken|"
    r"parken\s+(?:direkt\s+)?(?:am|auf\s+dem|vor\s+dem)\s+(?:hof|laden|haus|geschäft|markt)|"
    r"parkeergelegenheid|eigen\s+parkeerterrein|(?:gratis\s+)?parkeren\s+(?:op\s+het\s+erf|voor\s+de\s+deur)|"
    r"(?:free|customer|on[\-\s]?site|ample)\s+parking|parking\s+(?:on[\-\s]?site|at\s+the\s+farm|available|gratuit|privé)|"
    r"parcheggio\s+(?:gratuito|privato|riservato)|aparcamiento\s+gratuito|estacionamento\s+gratuito|"
    r"(?:bezpłatny|własny)\s+parking|parkování\s+(?:u\s+farmy|zdarma)|parkovanie\s+(?:pri\s+farme|zadarmo)|"
    r"удобн\w*\s+парковк\w*|парковка\s+(?:на\s+ферме|у\s+магазина|возле)|зручн\w*\s+парковк\w*"
    r")(?![^\W\d_])",
    re.I,
)
SITE_RESTAURANT_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"restaurant|hofrestaurant|bauernrestaurant|landrestaurant|gutshofrestaurant|"
    r"bauernstube|hofküche|hofkueche|hofgastronomie|"
    r"gaststätte|gaststaette|landgasthof|gutsschänke|straußwirtschaft|buschenschank|"
    r"boerderijrestaurant|eetcaf[eé]|ferme[\s\-]auberge|table\s+d['’]h[ôo]tes|"
    r"ristorante|trattoria|osteria|agriturismo\s+con\s+ristorante|"
    r"restauracja|restaurace|reštaurácia|étterem|restoran|ravintola|restaurang|ресторан"
    r")(?![^\W\d_])",
    re.I,
)
SITE_BUFFET_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"frühstücksbuffet|fruehstuecksbuffet|frühstücksbüfett|frühstücksbüffet|"
    r"schlemmerbuffet|brunchbuffet|kuchenbuffet|salatbuffet|bauernbuffet|hofbuffet|"
    r"mittagsbuffet|abendbuffet|spargelbuffet|grillbuffet|sonntagsbuffet|"
    r"ontbijtbuffet|lunchbuffet|boerenbuffet|brunch[\s\-]?buffet|"
    r"breakfast\s+buffet|lunch\s+buffet|dinner\s+buffet|all[\s\-]you[\s\-]can[\s\-]eat|"
    r"buffet|büfett|büffet|"
    r"шведский\s+стол|шведський\s+стіл|szwedzki\s+stół|bufet\s+śniadaniowy|"
    r"snídaňový\s+bufet|švédské\s+stoly|raňajkový\s+bufet|svédasztal|seisova\s+pöytä|smörgåsbord"
    r")(?![^\W\d_])",
    re.I,
)
RESTAURANT_B2B_NOISE_RE = re.compile(
    r"(?:"
    r"beliefer\w*[^.\n]{0,40}(?:restaurant|gastronomie|hotellerie)|"
    r"für\s+(?:die\s+)?(?:gastronomie|restaurants?|hotels?)|"
    r"in\s+ausgewählten\s+restaurants?|"
    r"(?:supply|deliver|wholesale)[^.\n]{0,35}restaurants?|"
    r"livraison\s+aux\s+restaurants?|pour\s+les\s+restaurants?|"
    r"поставля\w*[^.\n]{0,30}ресторан|для\s+ресторан|ресторан\w*[-\s]партн[её]р"
    r")",
    re.I,
)
SITE_ACCOMMODATION_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"ubytov[aá]n[ií]|ubytovanie|ubytovn[aěe]|penzion|penzión|přespat|prespat|nocleh|hostel(?:u|y)?|apartm[aá]n(?:y|ů|ech)?|"
    r"dvoul[uů][zž]kov\w*\s+pokoj\w*|[cč]ty[rř]l[uů][zž]kov\w*\s+pokoj\w*|v\s+hostelu|"
    r"ferienwohnung(?:en)?|ferienhaus|ferienhäuser|ferienhaeuser|gästezimmer|gaestezimmer|"
    r"gästehaus|gaestehaus|übernachtung(?:en)?|uebernachtung(?:en)?|übernachten|uebernachten|"
    r"urlaub\s+auf\s+dem\s+(?:bauernhof|winzerhof|hof)|bauernhofurlaub|winzerhotel|landhotel|hofhotel|weingutshotel|"
    r"wohnmobilstellpl[aä]tz\w*|stellpl[aä]tz\w*\s+für\s+wohnmobil\w*|obytn\w*\s+aut\w*|"
    r"overnachten|overnachting(?:en)?|vakantiewoning(?:en)?|vakantiehuis(?:je)?s?|gastenverblijf|gastenkamers?|"
    r"logeren\s+bij\s+de\s+boer|camperplaats(?:en)?|"
    r"bed\s*(?:&|and)\s*breakfast|b\s*&\s*b|guest\s*rooms?|guest\s*house|guesthouse|farm\s*stay|"
    r"holiday\s+(?:cottages?|apartments?)|accommodation|overnight\s+stay|"
    r"gîtes?|gites?|chambres?\s+d['’]h[ôo]tes?|hébergement|hebergement|meublé\s+de\s+tourisme|"
    r"alloggi[o]?|pernottamento|camere\s+e\s+appartamenti|camere\s+degli\s+ospiti|case\s+vacanza|ospitalità\s+rurale|"
    r"noclegi?|agroturystyka|pokoje\s+gościnne|kwatery\s+prywatne|pensjonat|"
    r"szállás\w*|vendégház\w*|panzió|"
    r"smještaj|smeštaj|prenoćište|prenociste|nastanitev|sobe\s+za\s+goste|"
    r"cazare|pensiune|camere\s+de\s+închiriat|"
    r"overnatning|övernattning|overnatting|boende|majoitus|gårdshotell|ferielejlighed\w*|"
    r"alojamiento|alojamento|casa\s+rural|turismo\s+rural|"
    r"проживання|проживание|ночлег|ночівля|гостьов\w*\s+(?:будин\w*|номер\w*)|гостев\w*\s+(?:дом\w*|номер\w*)|"
    r"hotel|(?:frühstücks|fruehstuecks|privat|gäste|gaeste|bauern|land|hof|winzer)?pension"
    r")(?![^\W\d_])",
    re.I,
)
ACCOMMODATION_NOISE_RE = re.compile(
    r"(?:"
    r"beliefer\w*[^.\n]{0,40}(?:hotel|gastronomie|hotellerie|pension)|"
    r"für\s+(?:die\s+)?(?:hotels?|hotellerie|gastronomie|pferde|hunde|katzen|tiere)|"
    r"(?:supply|deliver|wholesale)[^.\n]{0,35}hotels?|"
    r"in\s+der\s+(?:nähe|umgebung)[^.\n]{0,35}(?:hotel|pension|übernachtung)|"
    r"(?:hotel|pension|übernachtung)[^.\n]{0,35}in\s+der\s+(?:nähe|umgebung)|"
    r"nearby\s+hotels?|hotels?\s+nearby|in\s+de\s+buurt|"
    r"(?<![^\W\d_])in\s+pension(?![^\W\d_])|pferdepension|hundepension|katzenpension|tierpension|pferde[\s\-]?hotel|insekten[\s\-]?hotel|bienen[\s\-]?hotel|"
    r"поставля\w*[^.\n]{0,30}(?:отел|готел)|для\s+(?:отел|готел)"
    r")",
    re.I,
)
GASTRO_NAV_LINK_RE = re.compile(
    r"(?:speisekarte|tageskarte|frühstück|fruehstueck|buffet|büfett|büffet|brunch|"
    r"restaurant|gastronomie|hofcaf|bauerncaf|kaffeestube|küche|kueche|menu|menü|menue|eetcaf|ristorante|"
    r"spielplatz|streichelzoo|freigehege)",
    re.I,
)
ACCOMMODATION_NAV_LINK_RE = re.compile(
    r"(?:ubytov[aá]n|penzi[oó]n|nocleh|hostel|apartm[aá]n|ferienwohnung|fewo|ferienhaus|gästezimmer|gaestezimmer|gästehaus|gaestehaus|"
    r"übernacht|uebernacht|overnacht|vakantiewoning|gastenverblijf|camperplaats|wohnmobil|"
    r"gite|gîte|chambres|hebergement|hébergement|alloggi|pernottamento|nocleg|agroturystyk|"
    r"szallas|szállás|cazare|pensiune|smjestaj|smještaj|smestaj|smeštaj|"
    r"accommodation|lodging|guesthouse|farm[\-_]?stay|/stay\b|/rooms\b|/hotel\b|/pension\b|проживан|ночлег)",
    re.I,
)
SITE_ONLINE_ORDER_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"webshop|webbshop|webáruház|webaruhaz|online[\-\s]?shop|onlineshop|e[\-\s]?shop|eshop|online\s+store|"
    r"online\s+bestell\w*|bestel\s+online|order\s+online|commander\s+en\s+ligne|acquista\s+online|kup\s+online|"
    r"rendelj\s+online|online\s+rendel[eé]s|h[aá]zhozsz[aá]ll[ií]t[aá]s\w*|kisz[aá]ll[ií]t[aá]s\w*|"
    r"kos[aá]rba|a\s+kos[aá]rba|in\s+den\s+warenkorb|warenkorb|winkelwagen|winkelmand(?:je)?|"
    r"ajouter\s+au\s+panier|aggiungi\s+al\s+carrello|add\s+to\s+cart|shopping\s+cart|"
    r"do\s+koszyka|do\s+košíku|do\s+košíka|в\s+корзину|у\s+кошик|до\s+кошика|"
    r"интернет[\-\s]?магазин|інтернет[\-\s]?магазин|онлайн[\-\s]?заказ|онлайн[\-\s]?замовлення|"
    r"magazin\s+online|adaug[aă]\s+[îi]n\s+co[șs]|tienda\s+online|loja\s+online|"
    r"verkkokauppa|nettbutikk|netbutik|click\s*(?:&|and)\s*collect|"
    r"paketversand|versandkostenfrei|gratis\s+verzending|free\s+shipping"
    r")(?![^\W\d_])",
    re.I,
)
HTML_ONLINE_SHOP_RE = re.compile(
    r"(?:"
    r"/plugins/woocommerce/|"
    r"<meta\b[^>]+content\s*=\s*[\"']WooCommerce\b|"
    r"\b(?:wc_add_to_cart_params|woocommerce_params|wc-block-mini-cart|add_to_cart_button)\b|"
    r"class\s*=\s*[\"'][^\"']*\bwoocommerce-(?:no-)?js\b|"
    r"cdn\.shopify\.com|shopify-section|"
    r"var\s+prestashop\s*=|/modules/ps_shoppingcart|<meta\b[^>]+content\s*=\s*[\"']PrestaShop\b|"
    r"shopware-storefront|<meta\b[^>]+content\s*=\s*[\"']Shopware\b|"
    r"shoprenter\.hu|cdn\.shoprenter\.hu|unas\.hu/shop"
    r")",
    re.I,
)
NO_ONLINE_SHOP_RE = re.compile(
    r"(?:kein(?:en)?\s+(?:online[\-\s]?shop|webshop|versand)|no\s+(?:online\s+shop|webshop|shipping)|"
    r"geen\s+(?:webshop|online\s+shop)|pas\s+de\s+boutique\s+en\s+ligne)",
    re.I,
)
DIRECTIONS_HINT_RE = re.compile(
    r"("
    r"(?:gegenüber|tegenover|opposite)\s+(?:hausnummer|nr\.?|nummer|huisnummer)\s*\d+[a-zA-Z]?(?:[^.!?\n]{0,70})?"
    r"|\(\s*(?:hinterm?\s+(?:haus|gebäude|gebaeude|hof)|hinter\s+dem\s+(?:haus|gebäude|gebaeude|hof)|im\s+(?:hinter)?hof|eingang\s+(?:rückseite|rueckseite|hinten|hof)|rückseite|achter\s+het\s+(?:huis|gebouw)|behind\s+the\s+(?:building|house))\s*\)"
    r")",
    re.I,
)

# Multi-lingual pick-your-own (extends scraper.PICK_YOUR_OWN_RE with Nordic/IT/HU/Slavic)
EXTRA_PICK_YOUR_OWN_RE = re.compile(
    r"(?<![a-zäöüßåæøа-яё])(?:"
    r"självplock(?:ning)?|selvpluk(?:k)?|itsepoiminta|"
    r"auto[\-\s]?cueillette|cueillette\s+libre|raccolta\s+diretta|"
    r"szedd\s+magad|samosběr|samozber|samozbiór|самосбор"
    r")(?![a-zäöüßåæøа-яё])",
    re.I,
)

ORGANIC_KEYWORDS = (
    "bioland", "demeter", "naturland", "bio-hof", "biohof",
    "bio-zertifiziert", "ökologischer landbau", "biologisch", "skal",
    "eu-bio", "bio-siegel", "ekokeurmerk", "biodynamisch", "biologisch-dynamisch", "bio-dynamisch",
    "biologico", "biologica", "agricoltura biologica", "miele biologico", "vino biologico", "olio biologico",
    "agriculture biologique", "ekologiczny", "ekologiczne", "biofarma", "ekologické",
    "økologisk", "økologi", "ø-mærket", "ekologisk", "ekologiskt", "ekologiska", "krav-märkt", "kravmärkt",
    "luomu", "luomutila", "luomutuote", "luonnonmukainen",
)

EU_BIO_CERT_RE = re.compile(
    r"\b(?:DE|NL|BE|FR|IT|AT|CH|DK|SE|NO|FI|ES|PT|PL|CZ|SK|HU|HR|SI|RO|BG|EE|LV|LT)-BIO-\d{2,3}\b",
    re.I,
)

SELF_SERVICE_KEYWORDS = (
    "regiomat", "verkaufsautomat", "hofautomat", "milchautomat", "eierautomat",
    "selbstbedienung", "zelfbediening", "melktap", "milchtankstelle",
    "distributeur automatique", "distributore automatico",
    "mlekomat", "jajkomat", "mlékomat", "mliekomat", "samoobsluha", "samoobsługa",
    "selvbetjening", "självbetjäning", "itsepalvelu",
)

PREORDER_KEYWORDS = (
    "online bestellen", "bestel online", "vorbestellen", "vorbestellung",
    "afhaalcode", "abholcode", "abholfach", "abholstation",
    "click & collect", "click and collect", "réservez votre colis",
)

# Negation cues immediately preceding a payment or organic keyword (clause-scoped window)
NEGATION_BEFORE_RE = re.compile(
    r"(?<![a-zäöüßåæø])("
    r"kein|keine|keinen|keiner|keines|nicht|ohne|"
    r"no|not|without|"
    r"geen|niet|zonder|"
    r"pas\s+de|pas\s+d'|sans|aucun|aucune|"
    r"ingen|ikke|ej|utan|ei|senza|non"
    r")(?![a-zäöüßåæø])",
    re.I,
)

# Negation cues immediately following a keyword (e.g. "Selbstpflücke gibt es nicht mehr", "Verkostung derzeit nicht möglich")
NEGATION_AFTER_RE = re.compile(
    r"^\s*(?:ist|sind|wird|werden|gibt\s+es|haben\s+wir|bieten\s+wir|finden|findet|is|are|zijn|er\s+is)?\s*"
    r"(?:es\s+|hier\s+|derzeit\s+|aktuell\s+|momentan\s+|leider\s+|momentan\s+leider\s+|zurzeit\s+)*"
    r"(?:"
    r"nicht\s+mehr|nicht\s+möglich|nicht\s+angeboten|nicht\s+verfügbar|nicht\s+statt|nicht\s+vorhanden|"
    r"eingestellt|abgeschafft|leider\s+nicht(?:\s+mehr)?|"
    r"no\s+longer|not\s+(?:available|offered|possible)|discontinued|"
    r"niet\s+meer|niet\s+mogelijk|gestopt|"
    r"n['’]est\s+plus|plus\s+(?:disponible|possible|proposé)|"
    r"non\s+(?:più|disponibile)|ikke\s+(?:længere|lenger|mulig)|inte\s+längre|ei\s+(?:enää|saatavilla)|"
    r"больше\s+нет|не\s+проводится|не\s+предлагается|більше\s+немає"
    r")(?![^\W\d_])",
    re.I,
)

EXPLICIT_247_RE = re.compile(r"24\s*/\s*7|00:00\s*-\s*24:00", re.I)

# Online-shop context around "24/7" (e.g. "24/7 i netbutikken") must NOT mark physical farm shop as 24/7
ONLINE_SHOP_247_CONTEXT_RE = re.compile(
    r"(?:netbutik\w*|webshop\w*|webbshop\w*|verkkokaup\w*|online[\s\-]?shop|onlineshop|"
    r"e[\-\s]?shop|boutique\s+en\s+ligne|shop\s+online|internet[\s\-]?shop|интернет[\-\s]?магазин|"
    r"online\s+bestell\w*|bestellen\s+sie\s+rund\s+um\s+die\s+uhr)",
    re.I,
)

# Context-aware 24/7 detection (avoids false positives like "innerhalb 24 Stunden liefern")
SITE_247_RE = re.compile(
    r"(?:"
    r"24\s*/\s*7|"
    r"rund\s+um\s+die\s+uhr|"
    r"døgnet\s+rundt|dygnet\s+runt|"
    r"24\s*(?:stunden|std\.?|uur|hours?|timer|timmar)\s*(?:am\s+tag|per\s+dag|a\s+day)?\s*[,/·•&+\-]?\s*7\s*(?:tage|dagen|days?|dage|dagar)|"
    r"(?<!innerhalb\s)(?<!binnen\s)(?<!within\s)"
    r"24\s*(?:stunden|std\.?|uur)\s*(?:am\s+tag\s+|per\s+dag\s+)?"
    r"(?:geöffnet|offen|open|geopend|erreichbar|zugänglich|verfügbar|täglich|dagelijks|automat|regiomat|selbstbedienung|zelfbediening)"
    r")",
    re.I,
)

VENDING_MACHINE_SITE_RE = re.compile(
    r"(?<![a-zäöüßåæø])(?:regiomat|regiobox|verkaufsautomat|hofautomat|milchautomat|eierautomat|"
    r"flossomat|grillautomat|wurstautomat|frischeautomat|melktap|milchtankstelle|"
    r"distributeur\s+automatique|distributore\s+automatico)(?![a-zäöüßåæø])",
    re.I,
)

VENDING_HOURS_CUE_RE = re.compile(
    r"(?<![a-zäöüßåæø])(?:flossomat|regiomat|regiobox|verkaufsautomat|hofautomat|milchautomat|"
    r"eierautomat|automat|selbstbedienungs?[\-\s]?(?:point|hütte|laden|station|automat|bereich|raum|zone|shop|markt|verkauf|filiale)?|"
    r"sb[\-\s]?(?:point|hütte|laden|station|automat|bereich|raum|zone|shop|markt|verkauf|filiale)|zelfbediening\w*|melktap|milchtankstelle)(?![a-zäöüßåæø])",
    re.I,
)

# Context words right after "biologisch" that mean biodegradable/waste rather than organic food
ORGANIC_EXCLUDE_AFTER_RE = re.compile(
    r"^\s*[-/]?\s*(?:"
    r"abbaubar\w*|abgebaut\w*|kompostierbar\w*|zersetz\w*|verpackung\w*|"
    r"reinig\w*|kläranlage\w*|klaeranlage\w*|abfall\w*|müll\w*|"
    r"afbreekba\w*|composteerba\w*|afval\w*|verpakking\w*|"
    r"degradable|biodegradable|nedbrydelig\w*|nedbrytbar\w*"
    r")(?![a-zäöüßåæø])",
    re.I,
)

# Third-party supplier context (e.g. Lille Fjordgaard selling craft beer / natural wine "from local suppliers")
RESOLD_THIRD_PARTY_CONTEXT_RE = re.compile(
    r"(?:lokale\s+leverandører|lokala\s+leverantörer|local\s+suppliers?|lokale[rn]?\s+lieferanten|"
    r"producteurs?\s+locaux|местных\s+поставщиков|от\s+местных\s+производителей|fremdprodukte)",
    re.I,
)
THIRD_PARTY_SENSITIVE_L2 = {"beer", "craft_beer", "wine", "spirits"}

# Recipe, allergen, culinary pairing, archive heading & press quote noise cues (pan-European)
RECIPE_OR_PRESS_NOISE_RE = re.compile(
    r"(?:"
    r"rezept\w*|zutaten|zubereitung|backanleitung|backtipps?|backen\s+mit|"
    r"allergen\w*|zusatzstoffe|kann\s+spuren\s+von|enthält\s+spuren|nährwerte|allergy\s+advice|may\s+contain|"
    r"алерген\w*|аллерген\w*|склад\s*:|состав\s*:|alergeni|alergeny|allergének|allergeenid|"
    r"schmeckt\s+(?:besonders\s+)?(?:gut\s+)?zu|passt\s+(?:hervorragend\s+)?zu|"
    r"zu\s+käse|met\s+kaas|avec\s+du\s+fromage|con\s+formaggi|cu\s+brânz[ăa]|do\s+sera|k\s+sýru|"
    r"до\s+сиру|з\s+сиром|к\s+сыру|с\s+сыром|смакує\s+з|поєднується\s+з|сочетается\s+с|підходить\s+до|подавати\s+з|подавать\s+с|"
    r"verbesser\w*\s+(?:den\s+)?geschmack\s+von|verfeiner\w*\s+[^.\n]{0,30}(?:brot|kuchen|gericht)|"
    r"бджолин\w*\s+хліб|пчелин\w*\s+хлеб|перг[аиу]|bienenbrot|bee\s+bread|"
    r"медов\w*\s+пив\w*|пив\w*\s+(?:з|с)\s+мед\w*|honey\s+beer|honigbier|bière\s+au\s+miel|bere\s+cu\s+miere|piwo\s+miodowe|medové\s+pivo|mézes\s+sör|"
    r"архів\w*|архив\w*|archives?\b|"
    r"zeitungsartikel|aus\s+der\s+zeitung|wn\s+ascheberg|leserbrief|pressemitteilung|"
    r"preise\s+richten\s+sich\s+nach|orientier\w*\s+sich\s+an\s+den\s+preisen|örtlichen\s+metzger\w*|"
    r"recipe\w*|ingredients?|baking\s+tips?|pairs?\s+with|goes?\s+well\s+with|great\s+with\s+cheese|newspaper\s+article|"
    r"recept\w*|składniki|przepis\w*|wypieki|artykuł\s+prasowy|"
    r"ingredience|pečení|novinový\s+článek|rețet[ăe]|ingrediente|"
    r"рецепт\w*|ингредиент\w*|інгредієнт\w*|газет\w*\s+стат\w*|заголовок\s+стать\w*|рецепт\w*\s+випічк\w*|"
    r"гастроном\w*|пода(?:є|е|ё)т(?:ь)?ся\s+(?:з|с|к|до)|подавать\s+(?:с|к)|подавати\s+(?:з|до)|"
    r"к\s+блюдам\s+из|до\s+страв\s+з|блюд\w*\s+из|страв\w*\s+з|ідеально\s+(?:до|з)|идеально\s+(?:к|с)|"
    r"чудово\s+(?:до|з)|рекоменд\w*\s+(?:к|с|до|з)|закуск\w*|бел\w*\s+мяс\w*|красн\w*\s+мяс\w*|"
    r"se\s+servește\s+cu|se\s+serveste\s+cu|se\s+asociază\s+cu|asociere\s+culinar\w*|preparate\s+din|"
    r"served\s+with|ideal\s+with|perfect\s+with|great\s+with|accompan\w*|passt\s+zu|servieren\s+zu|begleiter\s+zu|"
    r"accord\s+mets|abbinament\w*|pasuje\s+do|podawać\s+do|"
    r"нотк\w*|ноти\b|ноты\b|відтінк\w*|оттенк\w*|присмак\w*|привкус\w*|післясмак\w*|послевкуси\w*|"
    r"аромат\w*|букет\w*|note\s+de\b|arome?\s+de\b|gust\s+de\b|notes?\s+of\b|hints?\s+of\b|"
    r"noten\s+von\b|aromen\s+von\b|geschmack\s+nach\b|tonen\s+van\b|nuty\b|tóny\b|flavo[u]?r\w*|"
    r"bestäub\w*|pollination|blühkalender|trachtpflanz\w*|bienenweide|nektar\w*|blütenpollen|buckfast|imkertipps?|bienenhaltung|"
    r"(?:im|in|mit|zu)\s+(?:joghurt|quark|müsli|tee|salatdressing)|müsli|salatdressing|dressing|marinade|hausmittel|erkältung|"
    r"aufs\s+brot|auf\s+dem\s+brot|zum\s+süßen|in\s+yogurt|with\s+yogurt|опылен\w*|медонос\w*|в\s+йогурт|с\s+творогом|"
    r"beilage\w*|gericht\w*|pfanne\w*|anbraten|gebraten\w*|braten\s+mit|kochen\s+mit|zubereiten|zubereitet\w*|abschmecken|würzen|gewürzt\w*|verfeiner\w*|"
    r"alternative\s+zu\s+fleisch|statt\s+fleisch|vegetarisch\w*|vegan\w*|weißes?\s+fleisch|festes?\s+fleisch|zartes?\s+fleisch|"
    r"omelett\w*|pfannkuchen|auflauf|ragout|risotto|suppe\w*|soße\w*|sauce\w*|salat\w*|quiche|"
    r"harmoniert\s+mit|kombination\s+mit|kombiniert\s+mit|eigne[nt]\s+sich\s+(?:als|für|zu|hervorragend|besonders|ideal|perfekt)|"
    r"ideal\s+(?:zu|für)|perfekt\s+(?:zu|für)|hervorragend\s+(?:zu|für)|wunderbar\s+(?:zu|für)|ob\s+zu\s+(?:fleisch|fisch|gemüse|eier)|"
    r"in\s+der\s+küche|küchentipp\w*|kochtipp\w*|kochidee\w*|genusstipp\w*|mit\s+frischen\s+kräutern|"
    r"side\s+dish|meat\s+substitute|meat\s+alternative|stir[\-\s]?fry|omelette|scrambled\s+eggs?|dishes?\s+with|cooking\s+with|"
    r"bijgerecht|vleesvervanger|roerei|gerechten?\s+met|accompagnement|substitut\s+de\s+viande"
    r")",
    re.I,
)

# Kvass / fermented bread-drink cues so "cvas de pâine" / "хлебный квас" never triggers bakery/bread
KVASS_BREAD_NOISE_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"cvas\w*|kvass?|квас\w*|brottrunk|brotkwas|kwas\s+chlebowy|chlebový\s+kvas|"
    r"băutur[ăa]\s+fermentat[ăa]|bautura\s+fermentata|ферментован\w*\s+нап\w*|ферментирован\w*\s+напит\w*"
    r")(?![^\W\d_])",
    re.I,
)
BAKERY_CONFIRM_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"пекарн\w*|булочн\w*|випічк\w*|выпечк\w*|brut[ăa]ri\w*|patiseri\w*|"
    r"bäckerei|baeckerei|hofbäckerei|bakkerij|boulangerie|bakery|panificio|piekarnia|pekárna|pekáreň"
    r")(?![^\W\d_])",
    re.I,
)

# Wine mentioned only as raw distillate / base for divin, cognac, or brandy (e.g. Calarasi Divin)
DISTILLATE_WINE_NOISE_RE = re.compile(
    r"(?:"
    r"винн\w*\s+дистил\w*|виноматеріал\w*|виноматериал\w*|виноградн\w*\s+спирт\w*|виноградн\w*\s+дистил\w*|"
    r"distilat\w*\s+de\s+vin|distilate\s+de\s+vin|divin\b|дивин\b|дівін\b|коньяк\w*|cognac|brandy|vinars"
    r")",
    re.I,
)

# Products that are frequently mentioned incidentally, in allergen tables, pairings, or recipe ingredients
NOISE_SENSITIVE_L2 = {
    "eggs", "bread", "flour", "beer", "craft_beer", "wine", "spirits",
    "poultry", "game", "beef", "pork", "sausages", "meat_general", "dairy_general",
    "yogurt", "butter", "milk", "vegetables", "potatoes", "herbs",
    "fish", "apples", "fruit", "berries", "strawberries", "cheese", "honey",
}

# Preorder / slaughter / sale-date schedule & local delivery cues (e.g. Hof Wahlkamp TERMINE / Bestellung / Verkaufstermin)
PREORDER_SCHEDULE_RE = re.compile(
    r"(?:"
    r"bestellung\s+bis(?:\s+zum)?|verkaufstermin\w*|schlachttermine?\w*|abholtermine?\w*|"
    r"vorbestellung\w*|auf\s+vorbestellung|termine\s+20\d\d|"
    r"pre[\-\s]?order\w*|order\s+by|collection\s+date\w*|slaughter\s+date\w*|"
    r"zamówienia\s+do|termin\s+odbioru|ubój|objednávky\s+do|termín\s+prodeje|"
    r"предзаказ\w*|заказ\s+до|сроки\s+убо\w*|дата\s+продаж\w*|передзамовлен\w*"
    r")",
    re.I,
)

LOCAL_DELIVERY_RE = re.compile(
    r"(?:"
    r"wir\s+liefern\b|liefern\s+wir\b|lieferservice\b|heimatlieferung\b|lieferung\s+nach\b|gegen\s+(?:einen\s+)?(?:kleinen\s+|geringen\s+)?aufpreis[^.\n]{0,40}liefer\w*|"
    r"we\s+deliver\b|home\s+delivery\b|local\s+delivery\b|dostawa\s+do\b|rozwozimy\b|rozvážíme\b|rozvážame\b|"
    r"доставка\s+в\b|доставляем\s+в\b|доставка\s+у\b"
    r")",
    re.I,
)


def _compile_bounded_keywords(keywords: tuple[str, ...] | list[str]) -> re.Pattern[str]:
    """Compile keywords with strict letter boundaries to prevent substring matches (e.g. skal in Skala, visa in Visagist)."""
    parts = []
    for kw in keywords:
        low = kw.lower()
        esc = re.escape(low)
        if low == "biologisch":
            parts.append(r"(?<![a-zäöüßåæø])biologisch(?:e[nrs]?)?(?![a-zäöüßåæø])")
        elif low in ("ec-karte", "ec karte", "kreditkarte", "girocard"):
            parts.append(rf"(?<![a-zäöüßåæø]){esc}[ns]?(?![a-zäöüßåæø])")
        elif low == "kontaktlos":
            parts.append(r"(?<![a-zäöüßåæø])kontaktlos(?:e[nsr]?)?(?![a-zäöüßåæø])")
        elif low == "bargeldlos":
            parts.append(r"(?<![a-zäöüßåæø])bargeldlos(?:e[nsr]?)?(?![a-zäöüßåæø])")
        elif low == "bio-zertifiziert":
            parts.append(r"(?<![a-zäöüßåæø])bio-zertifiziert(?:e[nrs]?)?(?![a-zäöüßåæø])")
        elif low == "økologisk":
            parts.append(r"(?<![a-zäöüßåæø])økologisk[e]?(?![a-zäöüßåæø])")
        else:
            parts.append(rf"(?<![a-zäöüßåæø]){esc}(?![a-zäöüßåæø])")
    return re.compile("|".join(parts), re.I)


def _build_extra_site_product_rules() -> list[tuple[re.Pattern[str], str, str]]:
    """
    Build supplementary European website product regexes strictly mapped to existing (l1, l2)
    keys present in scraper.PRODUCT_RULES so no unknown/untranslated keys are ever emitted.
    """
    valid_l2_to_l1: dict[str, str] = {}
    for entry in PRODUCT_RULES:
        if isinstance(entry, (list, tuple)) and len(entry) >= 3:
            a, b, c = entry[0], entry[1], entry[2]
            if isinstance(b, str) and isinstance(c, str):
                valid_l2_to_l1[c] = b
            elif isinstance(a, str) and isinstance(b, str):
                valid_l2_to_l1[b] = a

    def _pick_pair(*candidates: str) -> tuple[str, str] | None:
        for l2 in candidates:
            if l2 in valid_l2_to_l1:
                return valid_l2_to_l1[l2], l2
        return None

    raw_specs: list[tuple[tuple[str, ...], str]] = [
        # Beef (Ferme de la Gourdaine: viande de boeuf Aubrac; Hukanmäen tila: Highland / naudanliha)
        (("beef", "meat"), r"(?<![a-zäöüßåæø])(?:viande\s+de\s+b(?:oe|œ)uf|b(?:oe|œ)uf\s+(?:aubrac|charolais|limousin|bio)|naudanliha\w*|highland[\s\-–—]+(?:beef|(?:laatu)?liha\w*|nauta\w*|cattle)|oksekød|nötkött|storfekjøtt|carne\s+bovina)(?![a-zäöüßåæø])"),
        # Preserves / jarred meals / Mediterranean pantry jars (olives, tapenade, pesto, sauces, sun-dried tomatoes, terrines)
        (("preserves", "pantry"), r"(?<![a-zäöüßåæø])(?:plats\s+cuisinés?|bocaux|conserves?\s+(?:fermières?|artisanales?|maison)|eingewecktes?|eingemachtes?|tapenade|olives?\s+(?:en\s+saumure|dénoyautées?|noires?|vertes?|marinées?|à\s+l['’]huile)|tomates?\s+séchées?|caviar\s+d['’]aubergines?|sauces?\s+(?:pesto|basilic|tomate|arrabbiata|aubergines?|provençale|corse|maison|artisanale)|pesto|antipasti|sott['’]?olio|terrines?|rillettes?)(?![a-zäöüßåæø])"),
        # Ice cream (Lille Fjordgaard: hjemmelavet is / isbutik / gårdsglass / gelato)
        (("ice_cream", "dairy"), r"(?<![a-zäöüßåæøа-яё])(?:hjemmelavet\s+is|gård[\-\s]?is|isbutik|isbod|gårdsglass|glassbar|gelato\s+artigianale|bauernhofeis|hofeis|boerderij[\-\s]?ijs|glaces?\s+fermières?|домашне\w*\s+морожен\w*|лавк\w*\s+мороженого)(?![a-zäöüßåæøа-яё])"),
        # Eggs (Röe Gård: ägg; Nordic/FI)
        (("eggs",), r"(?<![a-zäöüßåæø])(?:ägg|æg|gårdsägg|kananmun(?:at|ia))(?![a-zäöüßåæø])"),
        # Vegetable / olive / rapeseed oil (Röe Gård: rapsolja; Frantoio Sammartino: olio extravergine)
        (("oil",), r"(?<![a-zäöüßåæø])(?:rapsolja|rapsolie|rypsiöljy|olio\s+extravergine|olio\s+d['’]oliva|frantoio\s+oleario|huile\s+d[\'’]olive|kallpressad\s+olja)(?![a-zäöüßåæø])"),
        # Juice (Ali-Alhan Tila: marjamehu / mehu / соки из ягод; Nordic must/most)
        (("juice",), r"(?<![a-zäöüßåæøа-яё])(?:marjamehu\w*|tuoremehu\w*|omenam?ehu\w*|mehut|äppelmust|æblemost|eplemost|jus\s+de\s+(?:pomme|fruits?)|соки?\s+из\s+[^\n.]{0,30}ягод)(?![a-zäöüßåæøа-яё])"),
        # Cured meat / sausages / smoked pork (Bauernstand Schaschel: Speck, Salami, Selcher, Leberkäse)
        (("sausages", "cured_meat", "meat"), r"(?<![a-zäöüßåæøа-яё])(?:speck|selcher|geselchtes|salami|leberkäse|bauernwurst|сельхер|копч[её]н\w*\s+свинин\w*|бекон\w*|салями)(?![a-zäöüßåæøа-яё])"),
        # Vegetables / peas (Röe Gård: ärtor; Ali-Alhan Tila: herne / горох)
        (("vegetables",), r"(?<![a-zäöüßåæøа-яё])(?:ärtor|ærter|herne(?:et|itä)?|свеж\w*\s+[^\n.]{0,20}горох)(?![a-zäöüßåæøа-яё])"),
        # Bread / sourdough (Lille Fjordgaard / Bauernstand Schaschel: surdejsbrød, bauernbrot)
        (("bread", "bakery"), r"(?<![a-zäöüßåæø])(?:surdejsbrød|surdegsbröd|bauernbrot|pain\s+au\s+levain)(?![a-zäöüßåæø])"),
        # Compound German farm cheeses (Biokäse, Hartkäse, Hirtenkäse, Bergkäse, Ziegenkäse, Camembert) — excludes Fleischkäse/Leberkäse
        (("cheese",), r"(?<![a-zäöüßåæø])(?:(?:bio-?|hof|bauern|berg|alm|hart|weich|frisch|schnitt|ziegen|schafs?|kuh|hirten|kräuter|kraeuter|rohmilch|natur|land|rahm|schimmel|grill|räucher|raeucher|gouda|butter)k(?:ä|ae)se|camembert|gouda|mozzarella|feta)(?![a-zäöüßåæø])"),
    ]

    compiled: list[tuple[re.Pattern[str], str, str]] = []
    for cand_l2s, pat in raw_specs:
        pair = _pick_pair(*cand_l2s)
        if pair:
            compiled.append((re.compile(pat, re.I), pair[0], pair[1]))
    return compiled


COMPILED_PRODUCT_RULES = list(compile_product_rules()) + _build_extra_site_product_rules()
COMPILED_COUNTRY_PRODUCT_RULES = compile_country_product_rules()
COMPILED_PAYMENT_RULES = {
    pay_key: _compile_bounded_keywords(kws)
    for pay_key, kws in PAYMENT_SITE_RULES.items()
}
COMPILED_ORGANIC_RE = _compile_bounded_keywords(ORGANIC_KEYWORDS)
COMPILED_SELF_SERVICE_RE = re.compile("|".join(re.escape(kw) for kw in SELF_SERVICE_KEYWORDS), re.I)
COMPILED_PREORDER_RE = re.compile("|".join(re.escape(kw) for kw in PREORDER_KEYWORDS), re.I)


class SSRFBlockedError(Exception):
    """Raised when a URL or redirect target violates SSRF / redirect safety rules."""


class SkipDomainRedirectError(Exception):
    """Raised when a live website redirects to a skipped social/aggregator domain (link stays visible)."""


class ParkedDomainError(Exception):
    """Raised when a URL or redirect lands on a parked domain or domain-broker directory."""


class DirectoryDomainError(Exception):
    """Raised when a URL or redirect lands on a known association/multi-farm directory."""


def utc_now() -> datetime:
    return datetime.now(timezone.utc)


def utc_now_iso() -> str:
    return utc_now().strftime("%Y-%m-%dT%H:%M:%SZ")


def _entry_fail_count(entry: dict[str, Any]) -> int:
    fc = entry.get("fail_count")
    if fc is not None:
        return int(fc)
    dc = entry.get("dead_count")
    if dc is not None:
        return int(dc)
    if entry.get("status") in ("dead", "ssl_error"):
        return 1
    return 0


def _is_legacy_social_redirect(entry: dict[str, Any]) -> bool:
    return (
        entry.get("status") == "blocked_ssrf"
        and "перенаправление на пропускаемый домен" in str(entry.get("error") or "").lower()
    )


def is_cache_fresh(
    entry: dict[str, Any],
    now: datetime | None = None,
    is_complete: bool = False,
) -> bool:
    checked_at = entry.get("checked_at")
    if not checked_at:
        return False
    if _is_legacy_social_redirect(entry):
        return False
    status = str(entry.get("status") or "error")
    if status == "ok" and int(entry.get("extract_version") or 1) < EXTRACT_VERSION:
        return False
    if status == "ok" and entry.get("subpages_skipped_slow"):
        ttl_hours = SLOW_SUBPAGES_SKIPPED_TTL_HOURS
    else:
        ttl_hours = COMPLETE_OK_TTL_HOURS if (status == "ok" and is_complete) else CACHE_TTL_HOURS.get(status, 12)
    if status in ("dead", "ssl_error"):
        fc = _entry_fail_count(entry)
        if fc < HIDE_LINK_FAIL_THRESHOLD:
            ttl_hours = FIRST_FAIL_RETRY_TTL_HOURS
        elif status == "dead" and fc >= DEAD_BACKOFF_THRESHOLD:
            ttl_hours = DEAD_BACKOFF_TTL_HOURS
    elif status == "error" and int(entry.get("error_count") or 0) >= ERROR_HIDE_THRESHOLD:
        ttl_hours = CACHE_TTL_HOURS["dead"]
    try:
        dt = datetime.strptime(checked_at, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
        ref_now = now or utc_now()
        delta = ref_now - dt
        if delta < timedelta(0):
            return False
        return delta < timedelta(hours=ttl_hours)
    except Exception:
        return False


def should_skip_url(url: str) -> bool:
    u = url.lower()
    return any(dom in u for dom in SKIP_DOMAINS)


def is_parked_domain(url: str) -> bool:
    host = (urllib.parse.urlparse(url).hostname or "").lower().rstrip(".")
    if not host:
        return False
    return any(host == dom or host.endswith("." + dom) for dom in PARKED_DOMAINS)


def is_directory_domain(url: str) -> bool:
    host = (urllib.parse.urlparse(url).hostname or "").lower().rstrip(".")
    if not host:
        return False
    return any(host == dom or host.endswith("." + dom) for dom in DIRECTORY_DOMAINS)


def is_public_ip(ip_str: str) -> bool:
    try:
        ip = ipaddress.ip_address(ip_str)
    except ValueError:
        return False
    if isinstance(ip, ipaddress.IPv6Address) and ip.ipv4_mapped is not None:
        ip = ip.ipv4_mapped
    if (
        ip.is_private
        or ip.is_loopback
        or ip.is_link_local
        or ip.is_multicast
        or ip.is_reserved
        or ip.is_unspecified
        or not ip.is_global
    ):
        return False
    return True


@functools.lru_cache(maxsize=2048)
def _resolve_host_ips(host: str, port: int) -> tuple[str, ...]:
    infos = socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)
    return tuple(dict.fromkeys(sockaddr[0] for _, _, _, _, sockaddr in infos))


def _to_idna_host(host: str) -> str:
    """Convert Unicode IDN hostname (e.g. gemüsehof-grobe.de) to lowercase ASCII Punycode."""
    clean = (host or "").strip().lower().rstrip(".")
    if not clean:
        return ""
    try:
        return clean.encode("idna").decode("ascii").lower()
    except Exception:
        return clean


def _encode_url_for_http(url: str) -> str:
    """Convert IRI (IDN domain / Unicode path or query like /öffnungszeiten) into ASCII HTTP URI for urllib."""
    p = urllib.parse.urlsplit(url)
    scheme = (p.scheme or "https").lower()
    host = _to_idna_host(p.hostname or "")
    if ":" in host and not host.startswith("["):
        host = f"[{host}]"
    netloc = f"{host}:{p.port}" if p.port is not None else host
    path = urllib.parse.quote(p.path or "", safe="/:@!$&'()*+,;=-._~%")
    query = urllib.parse.quote(p.query or "", safe="=&/:@!$'()*+,;?-._~%")
    return urllib.parse.urlunsplit((scheme, netloc, path, query, ""))


def validate_public_url(url: str, resolve_dns: bool = True) -> None:
    """Best-effort SSRF protection: validates scheme, host, port, and resolved IPs (supports IDN domains)."""
    parsed = urllib.parse.urlparse(url)
    scheme = (parsed.scheme or "").lower()
    if scheme not in ("http", "https"):
        raise SSRFBlockedError(f"Запрещённая схема URL: {scheme}")

    if parsed.username or parsed.password:
        raise SSRFBlockedError("URL с учётными данными запрещён")

    host = (parsed.hostname or "").strip().lower().rstrip(".")
    if not host:
        raise SSRFBlockedError("Пустой хост в URL")

    ascii_host = _to_idna_host(host)
    if ascii_host in ("localhost", "localhost.localdomain") or ascii_host.endswith((".local", ".internal", ".localhost")):
        raise SSRFBlockedError(f"Внутренний хост запрещён: {host}")

    try:
        port = parsed.port
    except ValueError as exc:
        raise SSRFBlockedError(f"Некорректный порт: {exc}") from exc
    if port not in ALLOWED_PORTS:
        raise SSRFBlockedError(f"Нестандартный порт запрещён: {port}")

    try:
        ipaddress.ip_address(ascii_host)
        if not is_public_ip(ascii_host):
            raise SSRFBlockedError(f"Внутренний IP запрещён: {host}")
        return
    except ValueError:
        pass

    if not resolve_dns:
        return

    resolved_port = port if port is not None else (443 if scheme == "https" else 80)
    ips = _resolve_host_ips(ascii_host, resolved_port)
    if not ips:
        raise SSRFBlockedError(f"Не удалось разрешить IP для хоста: {host}")

    for ip_str in ips:
        if not is_public_ip(ip_str):
            raise SSRFBlockedError(f"Хост {host} указывает на внутренний IP {ip_str}")


class SafeRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Redirect handler with strict hop limit and SSRF check on every redirect."""

    max_redirections = MAX_REDIRECTS

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        abs_url = urllib.parse.urljoin(req.full_url, newurl)
        if is_parked_domain(abs_url):
            raise ParkedDomainError(abs_url)
        if is_directory_domain(abs_url):
            raise DirectoryDomainError(abs_url)
        if should_skip_url(abs_url):
            raise SkipDomainRedirectError(abs_url)
        validate_public_url(abs_url, resolve_dns=True)
        return super().redirect_request(req, fp, code, msg, headers, _encode_url_for_http(abs_url))


# ================= SITE CLASSIFICATION (HIJACK / DIRECTORY / NON-DIRECT) =================

def extract_html_head_text(raw_html: str) -> str:
    """Extract <title> and meta description for organic/gambling/parked checks."""
    if not raw_html:
        return ""
    parts: list[str] = []
    tm = re.search(r"<title[^>]*>(.*?)</title>", raw_html[:20000], flags=re.I | re.S)
    if tm:
        parts.append(html_lib.unescape(re.sub(r"<[^>]+>", " ", tm.group(1))))
    for dm in re.finditer(
        r'<meta\b[^>]+(?:name|property)\s*=\s*["\'](?:description|og:title|og:description)["\'][^>]+content\s*=\s*["\']([^"\']+)["\']',
        raw_html[:20000],
        flags=re.I,
    ):
        parts.append(html_lib.unescape(dm.group(1)))
    return re.sub(r"\s+", " ", " ".join(parts)).strip()


def is_gambling_hijack(text: str, raw_html: str = "") -> bool:
    head = extract_html_head_text(raw_html)
    if head and GAMBLING_TITLE_RE.search(head):
        return True
    sample = f"{head}\n{text[:15000]}"
    matches = {m.group(0).lower() for m in GAMBLING_STRONG_RE.finditer(sample)}
    if len(matches) >= 3:
        return True
    if len(matches) >= 2 and any(
        kw in m
        for m in matches
        for kw in ("casino", "spillemyndigheden", "hent bonus", "free spin", "betting", "bookmaker", "kasino", "kasyno")
    ):
        return True
    return False


def is_directory_page(url: str, text: str, raw_html: str = "") -> bool:
    if is_directory_domain(url):
        return True
    head = extract_html_head_text(raw_html)
    sample = f"{head}\n{text[:6000]}"
    return bool(DIRECTORY_CONTENT_RE.search(sample))


_HEADING_TAG_RE = re.compile(r"<h[12]\b[^>]*>(.*?)</h[12]>", re.I | re.S)
_WP_ERROR404_BODY_RE = re.compile(r"<body\b[^>]*\berror404\b", re.I)
_EMPTY_ARCHIVE_HEADING_RE = re.compile(r"^\s*(?:архів(?:и)?|архив(?:ы)?|archives?)\s*$", re.I)


def is_soft_404(text: str, raw_html: str = "") -> bool:
    """Detect HTTP 200 soft-404 error pages & broken empty WordPress archive stubs across European languages."""
    head = extract_html_head_text(raw_html)
    if head and SOFT_404_TITLE_RE.search(head):
        return True
    if raw_html:
        if _WP_ERROR404_BODY_RE.search(raw_html[:35000]):
            return True
        for hm in _HEADING_TAG_RE.finditer(raw_html[:60000]):
            h_txt = html_lib.unescape(re.sub(r"<[^>]+>", " ", hm.group(1))).strip()
            if SOFT_404_BODY_RE.search(h_txt) or SOFT_404_TITLE_RE.search(h_txt):
                return True
            if len(text) < 500 and _EMPTY_ARCHIVE_HEADING_RE.match(h_txt):
                return True
    if len(text) < 10000 and SOFT_404_BODY_RE.search(text):
        return True
    return False


def is_offtopic_mismatch(text: str, raw_html: str = "") -> bool:
    """Detect non-food/off-topic hijacked or mismatched websites (e.g. billiards factory with zero food/drink cues)."""
    head = extract_html_head_text(raw_html)
    sample = f"{head}\n{text[:15000]}"
    if not OFFTOPIC_INDUSTRY_RE.search(sample):
        return False
    if HAS_ONSITE_SHOP_RE.search(sample):
        return False
    if FOOD_OR_DRINK_PROFILE_RE.search(sample):
        return False
    return True


def detect_non_direct_site(text: str, raw_html: str = "", extracted: dict[str, Any] | None = None) -> str | None:
    """
    Detect websites that clearly fall outside direct on-site farm/producer sales:
      1. Aggregators / marketplaces / partner-store networks (e.g. Secrets de Paysans)
      2. Explicit "no retail / online-only" or B2B private-label producers without on-site shop (e.g. Korpiahon Hunaja)
      3. Agrochemistry, mineral fertilizers, pesticides, farm machinery & corporate B2B (e.g. Galnaftohim)
      4. Pure Hotel / SPA / Resort / entertainment complexes without on-site farm shop (e.g. Publo)
      5. Industrial mass-market alcohol / brewery e-commerce shipping nationwide without farm shop (e.g. Uman Pivo)
      6. Wide retail distribution / stockist locator sites without any on-site shop signal (e.g. Streit-Zagonyi)
    Never excludes producers that have a confirmed on-site shop/cellar/tasting room.
    """
    head = extract_html_head_text(raw_html)
    sample = f"{head}\n{text[:45000]}"
    has_onsite = bool(HAS_ONSITE_SHOP_RE.search(sample))
    has_real_farm_producer = bool(REAL_FARM_OR_PRODUCER_RE.search(sample))
    has_hours = bool((extracted or {}).get("opening_hours") or (extracted or {}).get("self_service_hours"))

    # 0. Commercial 24/7 snack / American candy / soft-drink / vape vending kiosks (not farm/producer sales)
    if not has_real_farm_producer:
        if SNACK_KIOSK_STRONG_RE.search(sample):
            return "snack_kiosk_vending"
        kiosk_cues = {m.group(0).lower() for m in SNACK_KIOSK_CUES_RE.finditer(sample)}
        if len(kiosk_cues) >= 3:
            return "snack_kiosk_vending"

    # 1. Aggregator / marketplace / partner stores
    if AGGREGATOR_SITE_RE.search(sample):
        return "aggregator_marketplace"

    # 2. Explicit statement of no retail / online-only / B2B
    if EXPLICIT_NO_RETAIL_RE.search(sample):
        return "no_retail_b2b_or_online_only"
    if B2B_PRIVATE_LABEL_RE.search(sample) and ONLINE_ONLY_CUE_RE.search(sample) and not has_onsite:
        return "b2b_private_label"

    # 3. Agrochemistry / fertilizers / plant protection / farm machinery B2B
    agro_matches = {m.group(0).lower() for m in AGROCHEM_STRONG_RE.finditer(sample)}
    if (len(agro_matches) >= 2 and not has_onsite) or (len(agro_matches) >= 1 and not has_onsite and not (extracted or {}).get("products_l2")):
        return "agrochem_or_b2b_industrial"

    # 4. Pure Hotel / SPA / Resort / Bathhouse / Cottage leisure complex without on-site farm shop
    if not has_onsite:
        if HOTEL_SPA_COMPLEX_RE.search(sample):
            return "hotel_spa_hospitality"
        if ROOM_BOOKING_RE.search(sample) and re.search(r"(?<![^\W\d_])(?:spa|спа|wellness|resort|баня|лазня|сауна|sauna|чан|котедж\w*|коттедж\w*|будиночк\w*|домик\w*)(?![^\W\d_])", sample, re.I):
            return "hotel_spa_hospitality"
        bath_hits = {m.group(0).lower() for m in BATHHOUSE_LEISURE_CUE_RE.finditer(sample)}
        if len(bath_hits) >= 2:
            return "hotel_spa_hospitality"
        if CAMPING_CORE_RE.search(sample):
            lodging_hits = {m.group(0).lower() for m in CAMPING_LODGING_EXTRA_RE.finditer(sample)}
            if len(lodging_hits) >= 2 or (CAMPING_CORE_RE.search(head) and len(lodging_hits) >= 1):
                return "camping_glamping_resort"

    # 5. Chain retail / aggregator delivery apps (Glovo, Bolt Food, Wolt + store chain / app)
    if not has_onsite:
        has_agg_delivery = bool(AGGREGATOR_DELIVERY_RE.search(sample))
        has_chain = bool(RETAIL_CHAIN_RE.search(sample))
        if has_agg_delivery and (has_chain or MASS_ALCOHOL_BRAND_RE.search(sample)):
            return "chain_or_aggregator_delivery"
        if has_agg_delivery and re.search(r"(?<![^\W\d_])(?:glovo|bolt\s+food|uber\s+eats|wolt|lieferando)(?![^\W\d_])", sample, re.I):
            return "chain_or_aggregator_delivery"

    # 6. Mass-market brewery / alcohol e-commerce with nationwide delivery and no on-site farm shop
    if not has_onsite and NATIONWIDE_DELIVERY_RE.search(sample) and MASS_ALCOHOL_BRAND_RE.search(sample):
        return "mass_market_alcohol_ecommerce"

    # 7. Industrial producer with large partner/distributor network & no on-site farm shop (e.g. 350+ distributors)
    if not has_onsite:
        dist_num_m = _LARGE_DISTRIBUTOR_COUNT_RE.search(sample)
        if dist_num_m and int(dist_num_m.group(1)) >= 50:
            return "industrial_distributor_network"
        if _PARTNERS_AND_DISTRIBUTORS_RE.search(sample) and (
            not has_hours or _EXPORT_BEYOND_BORDERS_RE.search(sample) or MASS_ALCOHOL_BRAND_RE.search(sample)
        ):
            return "industrial_distributor_network"

    # 8. Beekeeping equipment / supply retailers (e.g. Medok, Imkereibedarf)
    if BEEKEEPING_EQUIPMENT_RE.search(sample):
        if not has_onsite or SITE_SHOP_OR_CART_RE.search(sample) or CHAIN_ECOMM_CUES_RE.search(sample) or CORPORATE_FACTORY_CUE_RE.search(sample):
            return "beekeeping_equipment_retail"

    # 9. Corporate industrial factories (HR dept, foreign trade dept, producer hotline, ISO 22000, holding email)
    if not has_onsite:
        if CORPORATE_HOLDING_EMAIL_RE.search(sample):
            return "corporate_industrial_factory"
        corp_hits = {m.group(0).lower() for m in CORPORATE_FACTORY_CUE_RE.finditer(sample)}
        if len(corp_hits) >= 2:
            return "corporate_industrial_factory"

    # 10. Multi-branch retail / taproom chains (e.g. Pravda multi-venue taprooms, multi-city retail stores)
    if not has_onsite:
        city_stores = {m.group(0).lower() for m in MULTI_CITY_STORE_RE.finditer(sample)}
        if len(city_stores) >= 2:
            return "multi_branch_chain"
        if RETAIL_CHAIN_RE.search(sample) and (SITE_SHOP_OR_CART_RE.search(sample) or CHAIN_ECOMM_CUES_RE.search(sample)):
            return "multi_branch_chain"
        if MULTI_VENUE_TAPROOM_RE.search(sample) and CHAIN_ECOMM_CUES_RE.search(sample):
            venue_hours_blocks = re.findall(r"\d{1,2}:\d{2}\s*[-–—]\s*\d{1,2}:\d{2}", sample)
            if len(venue_hours_blocks) >= 3:
                return "multi_branch_chain"

    # 11. Wide distribution / supermarket-only / pure e-commerce shipping without physical on-site shop or hours
    if not has_onsite and not has_hours:
        if SUPERMARKET_RETAIL_ONLY_RE.search(sample):
            return "wide_retail_distribution"
        ecomm_ship_hits = {m.group(0).lower() for m in ECOMM_SHIPPING_CUES_RE.finditer(sample)}
        if len(ecomm_ship_hits) >= 2:
            return "online_ecommerce_only"
        if DISTRIBUTION_LOCATOR_RE.search(sample):
            if DISTRIBUTION_MAP_HTML_RE.search(raw_html) or re.search(r"<select\b", raw_html, re.I):
                return "wide_retail_distribution"

    return None


# ================= OPENING HOURS EXTRACTION =================

# Full day names (unambiguous in any case)
FULL_DAY_TO_OSM = {
    "montag": "Mo", "montags": "Mo", "maandag": "Mo", "maandags": "Mo", "monday": "Mo", "lundi": "Mo", "lunedì": "Mo", "lunedi": "Mo",
    "poniedziałek": "Mo", "poniedzialek": "Mo", "pondělí": "Mo", "pondeli": "Mo", "pondelok": "Mo", "lunes": "Mo", "segunda-feira": "Mo", "segunda": "Mo",
    "mandag": "Mo", "mandage": "Mo", "måndag": "Mo", "måndagar": "Mo", "maanantai": "Mo", "maanantaisin": "Mo", "mánudagur": "Mo",
    "hétfő": "Mo", "hetfo": "Mo", "hétfőtől": "Mo", "hetfotol": "Mo", "hétfőn": "Mo", "hetfon": "Mo", "hétfőig": "Mo", "hetfoig": "Mo", "ponedjeljak": "Mo", "ponedeljek": "Mo", "ponedeljak": "Mo", "luni": "Mo",
    "понеділок": "Mo", "понеділка": "Mo", "понедельник": "Mo", "понедельника": "Mo", "понеделник": "Mo",
    "esmaspäev": "Mo", "esmaspaev": "Mo", "pirmdiena": "Mo", "pirmadienis": "Mo", "δευτέρα": "Mo", "δευτερα": "Mo", "e hënë": "Mo",

    "dienstag": "Tu", "dienstags": "Tu", "dinsdag": "Tu", "dinsdags": "Tu", "tuesday": "Tu", "mardi": "Tu", "martedì": "Tu", "martedi": "Tu",
    "wtorek": "Tu", "úterý": "Tu", "utery": "Tu", "utorok": "Tu", "martes": "Tu", "terça-feira": "Tu", "terca-feira": "Tu", "terça": "Tu",
    "tirsdag": "Tu", "tirsdage": "Tu", "tisdag": "Tu", "tisdagar": "Tu", "tiistai": "Tu", "tiistaisin": "Tu", "þriðjudagur": "Tu",
    "kedd": "Tu", "keddtől": "Tu", "keddtol": "Tu", "kedden": "Tu", "keddig": "Tu", "utorak": "Tu", "torek": "Tu", "marți": "Tu", "marţi": "Tu", "marti": "Tu",
    "вівторок": "Tu", "вівторка": "Tu", "вторник": "Tu", "вторника": "Tu",
    "teisipäev": "Tu", "teisipaev": "Tu", "otrdiena": "Tu", "antradienis": "Tu", "τρίτη": "Tu", "τριτη": "Tu", "e martë": "Tu",

    "mittwoch": "We", "mittwochs": "We", "woensdag": "We", "woensdags": "We", "wednesday": "We", "mercredi": "We", "mercoledì": "We", "mercoledi": "We",
    "środa": "We", "sroda": "We", "středa": "We", "streda": "We", "miércoles": "We", "miercoles": "We", "quarta-feira": "We",
    "onsdag": "We", "onsdage": "We", "onsdagar": "We", "keskiviikko": "We", "keskiviikkoisin": "We", "miðvikudagur": "We",
    "szerda": "We", "szerdától": "We", "szerdatol": "We", "szerdán": "We", "szerdan": "We", "szerdáig": "We", "szerdaig": "We", "srijeda": "We", "sreda": "We", "miercuri": "We",
    "середа": "We", "середи": "We", "среда": "We", "среды": "We", "сряда": "We",
    "kolmapäev": "We", "kolmapaev": "We", "trešdiena": "We", "tresdiena": "We", "trečiadienis": "We", "treciadienis": "We", "τετάρτη": "We", "τεταρτη": "We", "e mërkurë": "We",

    "donnerstag": "Th", "donnerstags": "Th", "donderdag": "Th", "donderdags": "Th", "thursday": "Th", "jeudi": "Th", "giovedì": "Th", "giovedi": "Th",
    "czwartek": "Th", "čtvrtek": "Th", "ctvrtek": "Th", "štvrtok": "Th", "stvrtok": "Th", "jueves": "Th", "quinta-feira": "Th",
    "torsdag": "Th", "torsdage": "Th", "torsdagar": "Th", "torstai": "Th", "torstaisin": "Th", "fimmtudagur": "Th",
    "csütörtök": "Th", "csutortok": "Th", "csütörtöktől": "Th", "csutortoktol": "Th", "csütörtökön": "Th", "csutortokon": "Th", "csütörtökig": "Th", "csutortokig": "Th", "četvrtak": "Th", "cetvrtak": "Th", "četrtek": "Th", "cetrtek": "Th", "joi": "Th",
    "четвер": "Th", "четверга": "Th", "четверг": "Th", "четвъртък": "Th",
    "neljapäev": "Th", "neljapaev": "Th", "ceturtdiena": "Th", "ketvirtadienis": "Th", "πέμπτη": "Th", "πεμπτη": "Th", "e enjte": "Th",

    "freitag": "Fr", "freitags": "Fr", "vrijdag": "Fr", "vrijdags": "Fr", "friday": "Fr", "vendredi": "Fr", "venerdì": "Fr", "venerdi": "Fr",
    "piątek": "Fr", "piatek": "Fr", "pátek": "Fr", "patek": "Fr", "piatok": "Fr", "viernes": "Fr", "sexta-feira": "Fr",
    "fredag": "Fr", "fredage": "Fr", "fredagar": "Fr", "perjantai": "Fr", "perjantaisin": "Fr", "föstudagur": "Fr",
    "péntek": "Fr", "pentek": "Fr", "péntektől": "Fr", "pentektol": "Fr", "pénteken": "Fr", "penteken": "Fr", "péntekig": "Fr", "pentekig": "Fr", "petak": "Fr", "petek": "Fr", "vineri": "Fr",
    "п'ятниця": "Fr", "п’ятниця": "Fr", "пʼятниця": "Fr", "пятниця": "Fr", "п'ятниці": "Fr", "пятниці": "Fr",
    "пятница": "Fr", "пятницы": "Fr", "пятницам": "Fr", "петък": "Fr",
    "reede": "Fr", "piektdiena": "Fr", "penktadienis": "Fr", "παρασκευή": "Fr", "παρασκευη": "Fr", "e premte": "Fr",

    "samstag": "Sa", "samstags": "Sa", "sonnabend": "Sa", "zaterdag": "Sa", "zaterdags": "Sa", "saturday": "Sa", "samedi": "Sa", "sabato": "Sa",
    "sobota": "Sa", "sábado": "Sa", "sabado": "Sa",
    "lørdag": "Sa", "lørdage": "Sa", "lördag": "Sa", "lördagar": "Sa", "lauantai": "Sa", "lauantaisin": "Sa", "laugardagur": "Sa",
    "szombat": "Sa", "szombattól": "Sa", "szombattol": "Sa", "szombaton": "Sa", "szombatig": "Sa", "subota": "Sa", "sâmbătă": "Sa", "sambata": "Sa", "sîmbătă": "Sa", "simbata": "Sa",
    "субота": "Sa", "суботи": "Sa", "суббота": "Sa", "субботы": "Sa", "събота": "Sa",
    "laupäev": "Sa", "laupaev": "Sa", "sestdiena": "Sa", "šeštadienis": "Sa", "sestadienis": "Sa", "σάββατο": "Sa", "σαββατο": "Sa", "e shtunë": "Sa",

    "sonntag": "Su", "sonntags": "Su", "zondag": "Su", "zondags": "Su", "sunday": "Su", "dimanche": "Su", "domenica": "Su",
    "niedziela": "Su", "neděle": "Su", "nedele": "Su", "nedeľa": "Su", "nedela": "Su", "domingo": "Su",
    "søndag": "Su", "søndage": "Su", "söndag": "Su", "söndagar": "Su", "sunnuntai": "Su", "sunnuntaisin": "Su", "sunnudagur": "Su",
    "vasárnap": "Su", "vasarnap": "Su", "vasárnaptól": "Su", "vasarnaptol": "Su", "vasárnapig": "Su", "vasarnapig": "Su", "nedjelja": "Su", "nedelja": "Su", "duminică": "Su", "duminica": "Su",
    "неділя": "Su", "неділі": "Su", "воскресенье": "Su", "воскресенья": "Su", "неделя": "Su",
    "pühapäev": "Su", "puhapaev": "Su", "svētdiena": "Su", "svetdiena": "Su", "sekmadienis": "Su", "κυριακή": "Su", "κυριακη": "Su", "e diel": "Su",

    "feiertag": "PH", "feiertage": "PH", "feiertags": "PH", "feestdag": "PH", "feestdagen": "PH",
    "holiday": "PH", "holidays": "PH", "helligdage": "PH", "helgdagar": "PH", "святкові дні": "PH", "праздники": "PH", "sărbători": "PH",

    "hverdage": "Mo-Fr", "hverdag": "Mo-Fr", "hétköznap": "Mo-Fr", "hetkoznap": "Mo-Fr", "munkanapokon": "Mo-Fr", "hétvégén": "Sa-Su", "hetvegen": "Sa-Su", "vardagar": "Mo-Fr", "ukedager": "Mo-Fr", "arkisin": "Mo-Fr",
    "werktags": "Mo-Fr", "werkdagen": "Mo-Fr", "weekdays": "Mo-Fr", "будні": "Mo-Fr", "будні дні": "Mo-Fr", "робочі дні": "Mo-Fr", "будни": "Mo-Fr", "будние дни": "Mo-Fr", "делнични дни": "Mo-Fr",
    "täglich": "Mo-Su", "taeglich": "Mo-Su", "dagelijks": "Mo-Su", "daily": "Mo-Su",
    "an 7 tagen die woche": "Mo-Su", "7 tage die woche": "Mo-Su", "7 dagen per week": "Mo-Su", "7 days a week": "Mo-Su", "7 jours sur 7": "Mo-Su",
    "hver dag": "Mo-Su", "alle dage": "Mo-Su", "alla dagar": "Mo-Su", "joka päivä": "Mo-Su",
    "tutti i giorni": "Mo-Su", "tous les jours": "Mo-Su", "todos los días": "Mo-Su", "todos os dias": "Mo-Su",
    "zilnic": "Mo-Su", "în fiecare zi": "Mo-Su", "in fiecare zi": "Mo-Su", "codziennie": "Mo-Su", "denně": "Mo-Su", "denne": "Mo-Su",
    "mindennap": "Mo-Su", "minden nap": "Mo-Su", "svaki dan": "Mo-Su", "vsak dan": "Mo-Su", "щодня": "Mo-Su", "щоденно": "Mo-Su",
    "ежедневно": "Mo-Su", "каждый день": "Mo-Su", "всеки ден": "Mo-Su", "iga päev": "Mo-Su", "katru dienu": "Mo-Su", "kasdien": "Mo-Su", "καθημερινά": "Mo-Su",
}

# Short abbreviations (require uppercase first letter when standalone to avoid "we do", "sam", "dim", "mar", "to", "pe")
SHORT_DAY_TO_OSM = {
    "mo": "Mo", "ma": "Mo", "mon": "Mo", "lun": "Mo", "mån": "Mo", "man": "Mo", "пн": "Mo", "пон": "Mo", "pn": "Mo", "pon": "Mo", "po": "Mo", "pr": "Mo", "hét": "Mo", "het": "Mo",
    "di": "Tu", "tu": "Tu", "tue": "Tu", "mar": "Tu", "ti": "Tu", "tis": "Tu", "tirs": "Tu", "вт": "Tu", "втр": "Tu", "wt": "Tu", "wto": "Tu", "uto": "Tu", "út": "Tu", "ot": "Tu",
    "mi": "We", "wo": "We", "we": "We", "wed": "We", "mer": "We", "mie": "We", "mié": "We", "ke": "We", "ons": "We", "ср": "We", "срд": "We", "śr": "We", "sr": "We", "śro": "We", "sro": "We", "sri": "We", "sre": "We", "st": "We", "tr": "We", "sze": "We",
    "do": "Th", "th": "Th", "thu": "Th", "jeu": "Th", "gio": "Th", "jue": "Th", "joi": "Th", "to": "Th", "tor": "Th", "tors": "Th", "чт": "Th", "чтв": "Th", "czw": "Th", "čet": "Th", "cet": "Th", "čt": "Th", "ce": "Th", "csüt": "Th", "csut": "Th", "cs": "Th",
    "fr": "Fr", "vr": "Fr", "fri": "Fr", "ven": "Fr", "vie": "Fr", "vin": "Fr", "pe": "Fr", "fre": "Fr", "пт": "Fr", "птн": "Fr", "pt": "Fr", "pią": "Fr", "pia": "Fr", "pet": "Fr", "pá": "Fr", "pk": "Fr", "pén": "Fr", "pen": "Fr",
    "sa": "Sa", "za": "Sa", "sat": "Sa", "sam": "Sa", "sab": "Sa", "sáb": "Sa", "sâm": "Sa", "sub": "Sa", "la": "Sa", "lör": "Sa", "lør": "Sa", "сб": "Sa", "сбт": "Sa", "sob": "Sa", "szo": "Sa", "se": "Sa",
    "so": "Su", "zo": "Su", "su": "Su", "sun": "Su", "dim": "Su", "dom": "Su", "dum": "Su", "sön": "Su", "søn": "Su", "вс": "Su", "нд": "Su", "нед": "Su", "ndz": "Su", "nd": "Su", "nie": "Su", "niedz": "Su", "ned": "Su", "ne": "Su", "sv": "Su", "vas": "Su",
    "ph": "PH",
}

ALL_DAY_TO_OSM = {**FULL_DAY_TO_OSM, **SHORT_DAY_TO_OSM}
AMBIGUOUS_LOWERCASE_SHORT = {
    "do", "sam", "dim", "mar", "mer", "lun", "ma", "sa", "so", "mo", "we", "fr", "di", "mi", "tu", "th", "vr", "za", "zo",
    "to", "ti", "ke", "pe", "la", "su", "man", "tor", "ons", "fre",
    "po", "st", "ne", "pr", "ot", "tr", "ce", "se", "sv", "pt", "pn", "wt", "pk",
    "nie", "nd", "sr", "pia", "pet", "dom", "gio", "vin", "vie", "sub", "mie", "cet", "het", "cs", "pen", "vas",
}

_DASH = r"[\-\u2010-\u2015\u2212]"
_DAY_ALT = "|".join(sorted((re.escape(k) for k in ALL_DAY_TO_OSM.keys()), key=len, reverse=True))
_DAY_TOK = rf"(?:{_DAY_ALT})\.?"
_TIME_UNIT = r"(?:uhr|uur|h\.?|hrs?|год\.?|ч\.?|час\.?|godz\.?|hod\.?|óráig|oraig|órától|oratol|óra|ora|ore|sati|val\.?|plkst\.?)"
_TIME_POINT = r"\d{1,2}(?:[:.]\d{2})"
_TIME_RANGE = rf"{_TIME_POINT}(?:\s*{_TIME_UNIT})?\s*(?:{_DASH}|bis|tot|to|til|till|до|alle|a|do|la)\s*{_TIME_POINT}(?:\s*{_TIME_UNIT})?"
_TIME_RANGE_SIMPLE = rf"\d{{1,2}}(?:\s*{_TIME_UNIT})?\s*(?:{_DASH}|bis|tot|to|til|till|до|do)\s*\d{{1,2}}\s*{_TIME_UNIT}"
_TIME_RANGE_BETWEEN = rf"(?:(?:zwischen|between|tussen)\s+)\d{{1,2}}(?:[:.]\d{{2}})?(?:\s*{_TIME_UNIT})?\s*(?:und|and|en)\s*\d{{1,2}}(?:[:.]\d{{2}})?(?:\s*{_TIME_UNIT})?"
_TIME_RANGE_CUED = rf"(?:(?:fra|kl\.?|klo|von|ab|from|alle|с|з|від|od|de\s+la)\s+)\d{{1,2}}(?:[:.]\d{{2}})?(?:\s*{_TIME_UNIT})?\s*(?:{_DASH}|bis|tot|to|til|till|до|do|la)\s*\d{{1,2}}(?:[:.]\d{{2}})?(?:\s*{_TIME_UNIT})?"
_TIME_RANGE_BARE = rf"\d{{1,2}}\s*{_DASH}\s*\d{{1,2}}(?![.:]\d|\s*(?:mal|x|km|kg|g|ml|l|€|\$|%|грн|lei|zł|kč|ft|eur|jahre|tage|days|дн|міс|рок|let|lat))"
_ANY_TIME_RANGE = rf"(?:{_TIME_RANGE}|{_TIME_RANGE_SIMPLE}|{_TIME_RANGE_BETWEEN}|{_TIME_RANGE_CUED}|{_TIME_RANGE_BARE})"

_HOURS_NO_APPT_BRIDGE = (
    r"(?:"
    r"(?:ohne\s+(?:vor)?anmeldung|ohne\s+termin(?:vereinbarung)?|"
    r"keine\s+(?:vor)?anmeldung\s+(?:nötig|noetig|erforderlich|notwendig)|"
    r"(?:vor)?anmeldung\s+nicht\s+(?:nötig|noetig|erforderlich|notwendig)|"
    r"no\s+(?:prior\s+)?appointment\s+(?:needed|required|necessary)|without\s+appointment|"
    r"zonder\s+afspraak|sans\s+rendez[\-\s]?vous)"
    r"\s*[,;:\-–—]?\s*"
    r")?"
)

_HOURS_PHRASE_BRIDGE = (
    _HOURS_NO_APPT_BRIDGE +
    r"(?:(?:immer|jeweils|stets|aktuell|derzeit)\s+)?"
    r"(?:"
    r"findet\s+(?:(?:ein|der|unser)\s+)?(?:werks|brauerei|hof|direkt|laden|ab[\-\s]?hof[\-\s]?|rampe[n]?|keller)?verkauf\s+"
    r"|in\s+der\s+zeit\s+"
    r"|(?:werks|brauerei|hof|direkt|laden)verkauf\s*[:,]?\s+"
    r"|\((?:werks|brauerei|hof|direkt|laden)verkauf\)\s*[:,]?\s+"
    r"|(?:haben|sind)\s+wir(?:\s+(?:für\s+sie|für\s+euch))?\s+"
    r")?"
)

SITE_HOURS_RULE_RE = re.compile(
    rf"(?<![^\W\d_])"
    rf"(?P<days>{_DAY_TOK}(?:\s*(?:{_DASH}|t/m|tot\s+en\s+met|bis\s+(?:einschließlich|einschl\.?|inkl\.?|inklusive)|bis|tot|to|til|till|по|до|do|/|&|,\s*(?:auch(?:\s+am)?|inkl\.?|inklusive)|,|\+|und\s+auch|und|en|and|og|och|ja|és|і|и|та|și|si|i|a)\s*{_DAY_TOK}){{0,6}})"
    rf"\s*[:,.]?\s*"
    rf"{_HOURS_PHRASE_BRIDGE}"
    rf"(?:(?:nyitva(?:\s+tartás)?\s+)|(?:(?:geöffnet|geoeffnet|offen|geopend|open|ouvert|åben|öppen|åpen|avoinna|deschis|nyitva|открыто|відчинено|працюємо|работаем)\s+)?(?:von|ab|van|vanaf|from|de\s+la|de|fra|kl\.?|klo|dalle|с|з|від|od)\s+)?"
    rf"(?P<times>{_ANY_TIME_RANGE}(?:(?:\s*(?:[,;&+/|]|und|en|and|og|och|ja|e|і|и|și|si)\s*|\s+){_ANY_TIME_RANGE}){{0,2}})",
    re.I,
)

# Standalone "by appointment" schedule (pan-European)
BY_APPOINTMENT_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"etter\s+avtale|efter\s+aftale|efter\s+överenskommelse|enligt\s+överenskommelse|"
    r"sopimuksen\s+mukaan|nach\s+(?:telefonischer\s+)?(?:vereinbarung|absprache)|"
    r"op\s+afspraak|sur\s+rendez[\-\s]?vous|su\s+appuntamento|by\s+appointment(?:\s+only)?|"
    r"po\s+dogovoru|uz\s+najavu|előzetes\s+bejelentkezés(?:sel|\s+alapján)|"
    r"cu\s+programare|doar\s+cu\s+programare|po\s+wcześniejszym\s+umówieniu|"
    r"po\s+předchozí\s+domluvě|po\s+dohode|con\s+cita\s+previa|por\s+marcação|"
    r"за\s+попередньою\s+домовленістю|за\s+записом|по\s+предварительной\s+записи|по\s+договоренности|"
    r"с\s+предварителна\s+уговорка|kokkuleppel|pēc\s+pieraksta|pagal\s+susitarimą|κατόπιν\s+ραντεβού"
    r")(?![^\W\d_])",
    re.I,
)

_MONTH_ALT = (
    r"januar|januari|january|janvier|gennaio|tammikuu|январ[ья]|"
    r"februar|februari|february|février|febbraio|helmikuu|феврал[ья]|"
    r"märz|maerz|maart|march|mars|marzo|maaliskuu|март[а]?|"
    r"april|avril|aprile|huhtikuu|апрел[ья]|"
    r"mai|mei|may|maj|maggio|toukokuu|ма[йя]|"
    r"juni|june|juin|giugno|kesäkuu|июн[ья]|"
    r"juli|july|juillet|luglio|heinäkuu|июл[ья]|"
    r"august|augustus|augusti|août|agosto|elokuu|август[а]?|"
    r"september|septembre|settembre|syyskuu|сентябр[ья]|"
    r"oktober|october|octobre|ottobre|lokakuu|октябр[ья]|"
    r"november|novembre|marraskuu|ноябр[ья]|"
    r"dezember|december|décembre|dicembre|joulukuu|декабр[ья]"
)

SEASONAL_WINDOW_RE = re.compile(
    rf"(?:(?:öffnungszeiten|openingstijden|opening\s+hours|geöffnet|geopend|open|saison|säsong|sæson|sesong|kausi)\s+)?"
    rf"(?:(?:von|vom|van|vanaf|ab|from|fra|från|dal)\s+)?"
    rf"(?P<m1>(?:\d{{1,2}}\.?\s+)?(?:{_MONTH_ALT}))"
    rf"\s*(?:bis|tot(?:\s+eind)?|t/m|to|til|till|al|[-–—])\s*"
    rf"(?P<m2>(?:\d{{1,2}}\.?\s+|eind\s+|ende\s+)?(?:{_MONTH_ALT}))",
    re.I,
)

SEASON_CLOSED_RE = re.compile(
    r"(?:"
    r"stänger\s+(?:igen\s+)?(?:helt\s+)?för\s+säsongen|stängt\s+för\s+säsongen|"
    r"lukket\s+for\s+sæsonen|stengt\s+for\s+sesongen|"
    r"suljettu\s+kaudelta|kausi\s+on\s+päättynyt|"
    r"saison\s+(?:ist\s+)?(?:beendet|vorbei)|gesloten\s+tot\s+het\s+volgende\s+seizoen|"
    r"closed\s+for\s+the\s+season|fermé\s+pour\s+la\s+saison|chiuso\s+per\s+la\s+stagione"
    r")",
    re.I,
)

HOURS_HEADING_RE = re.compile(
    r"(öffnungszeiten|oeffnungszeiten|openingstijden|opening\s+hours|horaires|ladenzeiten|verkaufszeiten|"
    r"hofladenzeiten|orari(?:\s+di\s+apertura)?|godziny\s+otwarcia|otevírací\s+doba|otváracie\s+hodiny|"
    r"horario|horário|åbningstider|öppettider|åpningstider|aukioloajat|nyitvatart[aá]s(?:i\s+id[oő])?|nyitva\s+tart[aá]s|radno\s+vrijeme|radno\s+vreme|"
    r"delovni\s+čas|program(?:\s+de\s+(?:lucru|funcționare|functionare))?|orar|"
    r"графік\s+роботи|години\s+роботи|час\s+роботи|робочий\s+час|режим\s+роботи|время\s+работы|рабочее\s+время|часы\s+работы|режим\s+работы|радно\s+време|"
    r"работно\s+време|lahtiolekuajad|darba\s+laiks|darbo\s+laikas|ώρες\s+λειτουργίας|ωράριο|opnunartími|orari\s+i\s+punës)",
    re.I,
)

DELIVERY_CONTEXT_BEFORE_RE = re.compile(
    r"(lieferung|lieferzeiten|versand|zustellung|delivery|bezorging|livraison|"
    r"center[\s\-]?management|betriebs-\s*und\s+verwaltungs|verwaltungsbüro|"
    r"support[\s\-]?center|центр\s+поддержки|центр\s+управления|bürozeiten|office\s+hours)\s*[:\-–]?\s*$",
    re.I,
)

SCHEMA_DAY_MAP = {
    "monday": "Mo", "tuesday": "Tu", "wednesday": "We", "thursday": "Th",
    "friday": "Fr", "saturday": "Sa", "sunday": "Su", "publicholidays": "PH",
}
DAY_ORDER = ["Mo", "Tu", "We", "Th", "Fr", "Sa", "Su", "PH"]


def _is_ambiguous_day_match(days_raw: str) -> bool:
    """Reject lowercase ambiguous 2-3 letter tokens when standalone (e.g., English 'do', 'we', 'so', 'to')."""
    stripped = days_raw.strip(" .")
    low = stripped.lower()
    if low in AMBIGUOUS_LOWERCASE_SHORT and stripped == low:
        return True
    return False


def _normalize_site_days(days_raw: str) -> str:
    low_full = re.sub(r"\s+", " ", days_raw.strip(" .").lower())
    if low_full in ALL_DAY_TO_OSM:
        return ALL_DAY_TO_OSM[low_full]
    tokens = re.split(
        rf"(\s*(?:{_DASH}|[/,&+]|,\s*(?:auch(?:\s+am)?|inkl\.?|inklusive))\s*|\s+(?:t/m|tot\s+en\s+met|bis\s+(?:einschließlich|einschl\.?|inkl\.?|inklusive)|bis|tot|to|til|till|по|до|und\s+auch|und|en|and|og|och|ja|és|a|do|i|e|і|и|та|și|si)\s+)",
        days_raw.strip(),
        flags=re.I,
    )
    out: list[str] = []
    for tok in tokens:
        t_clean = re.sub(r"\s+", " ", tok.strip(" .").lower())
        if not t_clean:
            continue
        if t_clean in ALL_DAY_TO_OSM:
            out.append(ALL_DAY_TO_OSM[t_clean])
        elif t_clean in ("-", "–", "—", "‐", "‑", "‒", "―", "−", "t/m", "tot en met", "bis", "bis einschließlich", "bis einschl", "bis inkl", "bis inklusive", "tot", "to", "til", "till", "по", "до", "do", "a"):
            out.append("-")
        else:
            out.append(",")
    joined = "".join(out)
    joined = re.sub(r",+", ",", joined).strip(",-")
    if "Mo-Su" in joined.split(","):
        parts_u = [x for x in joined.split(",") if x == "Mo-Su" or x == "PH"]
        joined = ",".join(dict.fromkeys(parts_u))
    return joined


def _normalize_site_times(times_raw: str) -> str | None:
    pairs = re.findall(
        rf"(\d{{1,2}})(?:[:.](\d{{2}}))?(?:\s*{_TIME_UNIT})?\s*(?:{_DASH}|bis|tot|to|til|till|до|alle|a|do|la)\s*(\d{{1,2}})(?:[:.](\d{{2}}))?",
        times_raw,
        flags=re.I,
    )
    if not pairs and re.search(r"\b(?:zwischen|between|tussen)\b", times_raw, re.I):
        pairs = re.findall(
            rf"(\d{{1,2}})(?:[:.](\d{{2}}))?(?:\s*{_TIME_UNIT})?\s*(?:und|and|en)\s*(\d{{1,2}})(?:[:.](\d{{2}}))?",
            times_raw,
            flags=re.I,
        )
    if not pairs:
        return None
    has_minutes_or_unit = bool(re.search(r"[:.]\d{2}|(?:uhr|uur|h\.?|hrs?|год\.?|ч\.?|час\.?|godz\.?|hod\.?|óra|ora|ore|sati|val\.?|kl\.?|klo)", times_raw, re.I))
    norm_ranges = []
    for h1, m1, h2, m2 in pairs:
        ih1, im1 = int(h1), int(m1 or "0")
        ih2, im2 = int(h2), int(m2 or "0")
        if not (0 <= ih1 <= 24 and 0 <= im1 <= 59 and 0 <= ih2 <= 24 and 0 <= im2 <= 59):
            return None
        if not has_minutes_or_unit:
            if not (5 <= ih1 <= 22 and 6 <= ih2 <= 24 and ih2 > ih1):
                return None
        if ih1 == 0 and im1 == 0 and ih2 == 0 and im2 == 0:
            return None
        if ih2 == 0 and im2 == 0 and ih1 > 0:
            ih2 = 24
        if ih1 == ih2 and im1 == im2:
            return None
        norm_ranges.append(f"{ih1:02d}:{im1:02d}-{ih2:02d}:{im2:02d}")
    return ", ".join(norm_ranges)


def _format_day_list_to_osm(days: list[str]) -> str:
    uniq = sorted(set(days), key=lambda d: DAY_ORDER.index(d) if d in DAY_ORDER else 99)
    if not uniq:
        return ""
    regular = [d for d in uniq if d != "PH"]
    has_ph = "PH" in uniq
    parts: list[str] = []
    if regular:
        idxs = [DAY_ORDER.index(d) for d in regular]
        start = prev = idxs[0]
        for idx in idxs[1:] + [None]:
            if idx is not None and idx == prev + 1:
                prev = idx
                continue
            if prev - start >= 2:
                parts.append(f"{DAY_ORDER[start]}-{DAY_ORDER[prev]}")
            elif prev == start + 1:
                parts.append(f"{DAY_ORDER[start]},{DAY_ORDER[prev]}")
            else:
                parts.append(DAY_ORDER[start])
            if idx is not None:
                start = prev = idx
    if has_ph:
        parts.append("PH")
    return ",".join(parts)


def _parse_jsonld_spec(spec_val: Any) -> str | None:
    specs = spec_val if isinstance(spec_val, list) else ([spec_val] if isinstance(spec_val, dict) else [])
    by_time: dict[str, list[str]] = {}
    for item in specs:
        if not isinstance(item, dict):
            continue
        opens = str(item.get("opens") or "").strip()
        closes = str(item.get("closes") or "").strip()
        if not opens or not closes:
            continue
        norm_t = _normalize_site_times(f"{opens[:5]}-{closes[:5]}")
        if not norm_t:
            continue
        raw_days = item.get("dayOfWeek")
        day_items = raw_days if isinstance(raw_days, list) else ([raw_days] if raw_days else [])
        for d in day_items:
            d_name = str(d).rsplit("/", 1)[-1].strip().lower()
            osm_d = SCHEMA_DAY_MAP.get(d_name)
            if osm_d:
                by_time.setdefault(norm_t, []).append(osm_d)
    if not by_time:
        return None
    rules = []
    for t_str, d_list in by_time.items():
        d_osm = _format_day_list_to_osm(d_list)
        if d_osm:
            rules.append(f"{d_osm} {t_str}")
    return _join_rules_safely(rules)


def _join_rules_safely(rules: list[str], max_len: int = 240) -> str | None:
    out: list[str] = []
    total = 0
    for r in rules:
        r_clean = r.strip()
        if not r_clean:
            continue
        add_len = len(r_clean) + (2 if out else 0)
        if total + add_len > max_len:
            break
        out.append(r_clean)
        total += add_len
    return "; ".join(out) if out else None


def extract_jsonld_hours(raw_html: str) -> str | None:
    for node in _iter_jsonld_nodes(raw_html):
        spec = node.get("openingHoursSpecification")
        if spec:
            parsed_spec = _parse_jsonld_spec(spec)
            if parsed_spec:
                return parsed_spec
        oh = node.get("openingHours")
        if isinstance(oh, str) and len(oh.strip()) >= 6:
            rules = [r.strip() for r in oh.split(";") if r.strip()]
            joined = _join_rules_safely(rules)
            if joined:
                return joined
        if isinstance(oh, list):
            strs = [str(x).strip() for x in oh if isinstance(x, str) and x.strip()]
            joined = _join_rules_safely(strs)
            if joined:
                return joined
    return None


def _compact_hours_entries(entries: list[tuple[str, str]]) -> list[str]:
    """Merge consecutive single-day rules with identical time ranges (e.g. We, Th, Fr -> We-Fr)."""
    if not entries:
        return []
    single_days = set(DAY_ORDER[:-1])  # Mo..Su
    out: list[str] = []
    i = 0
    while i < len(entries):
        d_str, t_str = entries[i]
        if d_str in single_days:
            group = [d_str]
            j = i + 1
            while j < len(entries):
                nd, nt = entries[j]
                if nt == t_str and nd in single_days and DAY_ORDER.index(nd) == DAY_ORDER.index(group[-1]) + 1:
                    group.append(nd)
                    j += 1
                else:
                    break
            if len(group) >= 3:
                out.append(f"{group[0]}-{group[-1]} {t_str}")
            elif len(group) == 2:
                out.append(f"{group[0]},{group[1]} {t_str}")
            else:
                out.append(f"{group[0]} {t_str}")
            i = j
        else:
            out.append(f"{d_str} {t_str}")
            i += 1
    return out


_HU_TOL_IG_RE = re.compile(
    r"\b(hétfőtől|hetfotol|keddtől|keddtol|szerdától|szerdatol|csütörtöktől|csutortoktol|péntektől|pentektol|szombattól|szombattol|vasárnaptól|vasarnaptol)"
    r"\s+(hétfőig|hetfoig|keddig|szerdáig|szerdaig|csütörtökig|csutortokig|péntekig|pentekig|szombatig|vasárnapig|vasarnapig)\b",
    re.I,
)
_HU_SINGLE_DAY_RANGE_RE = re.compile(
    r"(?<![A-Za-zÄÖÜäöüßÉéÁáÓóÖöŐőÚúÜüŰűÍí])(H|K|Sze|Cs|P|Szo|V)\s*[\-\u2010-\u2015\u2212]\s*(H|K|Sze|Cs|P|Szo|V)(?=\s*[:,]?\s*\d{1,2}[:.]\d{2})",
)
_HU_SINGLE_TO_FULL = {"H": "Hétfő", "K": "Kedd", "Sze": "Szerda", "Cs": "Csütörtök", "P": "Péntek", "Szo": "Szombat", "V": "Vasárnap"}


def _scan_hours_in_text(segment: str) -> list[str]:
    segment = _HU_TOL_IG_RE.sub(r"\1 - \2", segment)
    segment = _HU_SINGLE_DAY_RANGE_RE.sub(
        lambda m: f"{_HU_SINGLE_TO_FULL[m.group(1)]}-{_HU_SINGLE_TO_FULL[m.group(2)]}",
        segment,
    )
    pairs: list[tuple[str, str]] = []
    seen: set[str] = set()
    for m in SITE_HOURS_RULE_RE.finditer(segment):
        days_raw = m.group("days")
        if _is_ambiguous_day_match(days_raw):
            continue
        before = segment[max(0, m.start() - 120): m.start()]
        if DELIVERY_CONTEXT_BEFORE_RE.search(before):
            continue
        days_norm = _normalize_site_days(days_raw)
        times_norm = _normalize_site_times(m.group("times"))
        if not days_norm or not times_norm:
            continue
        key = f"{days_norm} {times_norm}"
        if key not in seen:
            seen.add(key)
            pairs.append((days_norm, times_norm))
        if len(pairs) >= 7:
            break
    return _compact_hours_entries(pairs)


_BARE_TIME_UNIT = r"(?:uhr|uur|h\.?|hrs?|год\.?|ч\.?|час\.?|godz\.?|hod\.?|óra|ora|ore|sati|časova|casova|val\.?|plkst\.?)"
_BARE_TIME_RANGE_STRICT = re.compile(
    rf"(?:"
    rf"\d{{1,2}}:\d{{2}}\s*(?:{_DASH}|bis|tot|to|til|till|до|alle|a|do|la)\s*\d{{1,2}}:\d{{2}}(?:\s*{_BARE_TIME_UNIT})?"
    rf"|\d{{1,2}}(?:[:.]\d{{2}})?\s*(?:{_DASH}|bis|tot|to|til|till|до|do)\s*\d{{1,2}}(?:[:.]\d{{2}})?\s*{_BARE_TIME_UNIT}"
    rf")",
    re.I,
)
_PROSE_OPEN_HOURS_RE = re.compile(
    rf"(?<![^\W\d_])(?:открыт[аоы]?|відчинен[аоі]?|otvoren[ao]?|geöffnet|geoeffnet|geopend|open|ouvert[es]?|apert[oa])"
    rf"\s+(?:(?:с|з|від|od|von|ab|van|vanaf|from|de\s+la|de|dalle)\s+)?"
    rf"(?P<times>\d{{1,2}}:\d{{2}}\s*(?:{_DASH}|bis|tot|to|til|till|до|alle|a|do|la)\s*\d{{1,2}}:\d{{2}})",
    re.I,
)


def _extract_bare_time_range(segment: str) -> str | None:
    """Extract a concrete time range (e.g. 'od 9:00 do 17:00' -> '09:00-17:00') without matching calendar dates."""
    matches = [m.group(0) for m in _BARE_TIME_RANGE_STRICT.finditer(segment)]
    if not matches:
        return None
    return _normalize_site_times(", ".join(matches[:2]))


def extract_hours_from_text(text: str, raw_html: str = "") -> str | None:
    if raw_html:
        jld = extract_jsonld_hours(raw_html)
        if jld:
            return jld

    bare_heading_fallback: str | None = None
    by_appt_heading_fallback = False
    # Prefer matches inside a dedicated Opening Hours section when present (skipping admin/office blocks)
    for hm in HOURS_HEADING_RE.finditer(text):
        before_h = text[max(0, hm.start() - 120): hm.start()]
        if DELIVERY_CONTEXT_BEFORE_RE.search(before_h):
            continue
        window = text[hm.end(): hm.end() + 700]
        scoped = _scan_hours_in_text(window)
        if scoped:
            return _join_rules_safely(scoped)
        if bare_heading_fallback is None:
            bare_cand = _extract_bare_time_range(window[:100])
            if bare_cand:
                bare_heading_fallback = bare_cand
        if bare_heading_fallback is None and BY_APPOINTMENT_RE.search(window[:140]):
            by_appt_heading_fallback = True

    # Fallback: scan full page text for concrete weekday+time rules
    full_matches = _scan_hours_in_text(text)
    if full_matches:
        return _join_rules_safely(full_matches)

    # Fallback: bare time range directly under an Opening Hours heading (e.g. "RADNO VREME: od 9:00 do 17:00")
    if bare_heading_fallback:
        return bare_heading_fallback

    # Fallback: prose "open from HH:MM to HH:MM" (e.g. "Дегустационный зал открыт с 9:00 до 17:00")
    pm = _PROSE_OPEN_HOURS_RE.search(text[:12000])
    if pm:
        before_p = text[max(0, pm.start() - 120): pm.start()]
        if not DELIVERY_CONTEXT_BEFORE_RE.search(before_p):
            norm_p = _normalize_site_times(pm.group("times"))
            if norm_p:
                return norm_p

    # Fallback: standalone "by appointment" cue (only when no concrete hours exist on the page)
    if by_appt_heading_fallback or BY_APPOINTMENT_RE.search(text[:6000]):
        return "by appointment"
    return None


_VERBAL_HOURS_STOP_LINE_RE = re.compile(
    r"(?:©|copyright|all\s+rights\s+reserved|impressum|datenschutz|privacy|cookie|algemene\s+voorwaarden|"
    r"www\.|https?://|@[a-z0-9.\-]+\.[a-z]{2,}|"
    r"^(?:kontakt|contact|adresse|adres|telefoon|telefon|tel\.?|e-?mail|route|anfahrt)\b)",
    re.I,
)
_VERBAL_DAY_OR_MONTH_RE = re.compile(
    rf"(?<![^\W\d_])(?:{'|'.join(sorted((re.escape(k) for k in FULL_DAY_TO_OSM.keys()), key=len, reverse=True))}|{_MONTH_ALT})(?![^\W\d_])",
    re.I,
)


def extract_verbal_hours_note(text: str) -> str | None:
    """
    When a website has an Opening Hours heading followed by a verbal/seasonal day schedule
    without numeric time ranges (e.g. 'April–Oct: Wed–Sun; Dec–Feb: Fri–Sat'), extract a clean
    short paragraph (<=400 chars) so it can be stored in `notes` and auto-translated via DeepL.
    """
    for hm in HOURS_HEADING_RE.finditer(text):
        before_h = text[max(0, hm.start() - 120): hm.start()]
        if DELIVERY_CONTEXT_BEFORE_RE.search(before_h):
            continue
        window = text[hm.end(): hm.end() + 550]
        window = re.sub(r"^[\s:–—\-]+", "", window)
        raw_lines = [ln.strip() for ln in window.split("\n") if ln.strip()]
        kept: list[str] = []
        total_len = 0
        for ln in raw_lines:
            if _VERBAL_HOURS_STOP_LINE_RE.search(ln):
                break
            if not kept and len(ln) <= 22 and ln.endswith(":"):
                continue
            if total_len + len(ln) + (1 if kept else 0) > 400:
                break
            kept.append(ln)
            total_len += len(ln) + (1 if len(kept) > 1 else 0)
            if len(kept) >= 6:
                break
        if not kept:
            continue
        candidate = re.sub(r"\s+", " ", " ".join(kept)).strip()
        if len(candidate) < 25:
            continue
        found_tokens = {m.group(0).lower() for m in _VERBAL_DAY_OR_MONTH_RE.finditer(candidate)}
        if len(found_tokens) >= 2:
            return candidate
    return None


def _has_physical_247_match(text: str) -> bool:
    """Return True if 24/7 appears in text outside an online-shop context (e.g. '24/7 i netbutikken')."""
    for m in SITE_247_RE.finditer(text):
        clause_start = max(0, m.start() - 45)
        clause_end = min(len(text), m.end() + 45)
        left = re.split(r"[.!?\n]", text[clause_start:m.start()])[-1]
        right = re.split(r"[.!?\n]", text[m.end():clause_end])[0]
        local_sentence = f"{left} {m.group(0)} {right}"
        if ONLINE_SHOP_247_CONTEXT_RE.search(local_sentence):
            continue
        if NEGATION_BEFORE_RE.search(left):
            continue
        return True
    return False


def extract_self_service_hours(text: str) -> str | None:
    """Extract dedicated vending / self-service schedule near an automat/self-service heading."""
    for m in VENDING_HOURS_CUE_RE.finditer(text):
        win = text[m.end(): m.end() + 180]
        cut = re.search(
            r"(?<![a-zäöüßåæø])(?:vorbestellung|vorbestellen|abholung|hofladen|ladenzeiten|wochenmärkte)(?![a-zäöüßåæø])",
            win,
            re.I,
        )
        if cut:
            win = win[: cut.start()]
        if _has_physical_247_match(win):
            return "24/7"
        scoped = _scan_hours_in_text(win)
        if scoped:
            return _join_rules_safely(scoped)
    return None


# ================= PHONE, ADDRESS & SUBPAGE EXTRACTION =================

TEL_LINK_RE = re.compile(r'href\s*=\s*["\']tel:([^"\']+)["\']', re.I)
LABELED_PHONE_RE = re.compile(
    r"(?<![^\W\d_])(?:tel\.+(?:\s*(?:shop|ufficio|office|laden|butik|direkt))?|tel(?:\s*(?:shop|ufficio|office|laden|butik|direkt))?|"
    r"telefonisch|per\s+telefon|telefon|telefonnummer|telefoon|telefono|tālr\.?|τηλ\.?|"
    r"tlf\.?|puh\.?|puhelin|mobil|mobiltelefon|mobile|cell\.?|cellulare|handy|fon|by\s+phone|phone|par\s+téléphone|tél\.?|gsm|"
    r"telefonicznie|telefonicky|тел\.+|тел|телефон[уа]?|моб(?:\.\s*тел\.?)?|мобільн\w*(?:\s+телефону)?|мобильн\w*(?:\s+телефону)?|по\s+(?:мобільному\s+|мобильному\s+)?телефону|телефоном|номеру|viber|вайбер)"
    r"(?:\s+(?:vereinbart\s+werden|erreichbar|unter|anfragen|bestellen))?"
    r"\s*[:.(]?\s*"
    r"((?:\(\+\d{1,3}\)|\+?\d)[\d\s./\-–—()]{5,24}\d)",
    re.I,
)
FAX_BEFORE_RE = re.compile(
    r"(?:(?:tele)?fax(?:[\s\-]?(?:nr\.?|nummer|no\.?))?|факс)\s*[:.\-–—]*\s*$",
    re.I,
)

PARTNER_LIST_START_RE = re.compile(
    r"(?:"
    r"(?:auch\s+)?(?:in|bei)\s+folgenden\s+(?:geschäften|geschaeften|läden|laeden|märkten|maerkten|gastronomien|restaurants?|bars?|partnern|händlern|haendlern|verkaufsstellen)|"
    r"(?:erhältlich|erhaeltlich|zu\s+kaufen|gibt\s+es)\s+(?:auch\s+)?(?:in|bei)\s+folgenden|"
    r"unsere\s+(?:verkaufspartner|handelspartner|wiederverkäufer|wiederverkaeufer|händler|haendler|bezugsquellen)|"
    r"(?:also\s+available|available\s+at)\s+(?:the\s+following\s+)?(?:stores|shops|stockists|restaurants)|"
    r"(?:ook\s+)?verkrijgbaar\s+(?:bij|in)\s+(?:de\s+volgende|onderstaande)|"
    r"(?:également\s+)?disponible\s+(?:dans|chez)\s+(?:les\s+)?(?:magasins|points\s+de\s+vente|partenaires)"
    r")",
    re.I,
)

PHONE_SHOP_CUE_RE = re.compile(
    r"(?:shop|wine\s*shop|wine\s*store|hofladen|butik|laden|boutique|vendita|cantina|frantoio|spaccio|direkt|direct|крамниц|лавк|магазин)",
    re.I,
)
PHONE_OFFICE_CUE_RE = re.compile(
    r"(?:ufficio|office|büro|verwaltung|sede\s+legale|administration|management|presse|wholesale|großhandel|b2b|відділ\s+збуту|бухгалтері|офіс|офис)",
    re.I,
)

ADDRESS_HEADING_RE = re.compile(
    r"(?<![^\W\d_])(adresse|anschrift|standort|so\s+finden\s+sie\s+uns|kontakt|kontaktinformasjon|contactez[\-\s]nous|contact|contacte|date\s+de\s+contact|"
    r"contatti|dove\s+siamo|yhteystiedot|ota\s+yhteyttä|adresa|hofladen|anfahrt|adres|bezoekadres|kapcsolat|"
    r"sede\s+frantoio|wine\s+shop|wine\s+store|stabilimento|address|location|locations|locație|locatie|"
    r"локація|локация|контактна\s+інформація|контакти|контакты|адреса|адрес|місцезнаходження|як\s+нас\s+знайти|бронирование|бронювання|rezervare|rezervări|επικοινωνία)(?![^\W\d_])",
    re.I,
)
AGENCY_OR_LEGAL_BEFORE_RE = re.compile(
    r"(webdesign|agentur|realisierung|umsetzung|erstellt\s+von|gestaltung|hoster|provider|by\s+sitisulweb|"
    r"amtsgericht|registergericht|handelsregister|aufsichtsbehörde|datenschutzbeauftragte|"
    r"streitbeilegung|europäische\s+kommission|verbraucherschlichtungsstelle)",
    re.I,
)
SHOP_ADDR_CUE_RE = re.compile(
    r"(?:wine\s+shop|wine\s+store|sede\s+frantoio|frantoio|cantina|stabilimento|spaccio|punto\s+vendita|"
    r"hofladen|werksverkauf|brauereiverkauf|gårdbutik|gårdsbutik|gårdsbutikk|tilamyymälä|boutique|bezoekadres|besuchsadresse|dove\s+siamo)",
    re.I,
)
LEGAL_HQ_CUE_RE = re.compile(
    r"(?:sede\s+legale|legal\s+address|postadres|postanschrift|rechnungsadresse|"
    r"betriebs-\s*und\s+verwaltungs|center[\s\-]?management|"
    r"счет[а]?[\-\s]?фактур\w*|счёт[\-\s]?фактур\w*|рахунок[\-\s]?фактур\w*|"
    r"юридичн\w*\s+адрес\w*|юридическ\w*\s+адрес\w*|sediu\s+social|facturare)",
    re.I,
)

# Pan-European uppercase / lowercase characters (Latin + Romanian + Baltic + Slavic + Cyrillic)
_UC = r"A-ZÄÖÜÅÆØÉÈÊËÀÂÇÎÏÔÙÛÑÓÚÍÁÝČĎĚŇŘŠŤŮŽŁŚŹŻĆŃŐŰĐĂȘȚŞŢĀĒĢĪĶĻŅŪĖĮŲА-ЯЁІЇЄҐ"
_LC = r"a-zäöüßåæøéèêëàâçîïôùûñóúíáýčďěňřšťůžłśźżćńőűđășțşţāēģīķļņūėįųа-яёіїєґ"
_AL = _UC + _LC

# Common European street suffix/prefix patterns
_STREET_SUFFIX = (
    r"(?:straße|strasse|str\.|weg|gasse|platz|allee|ring|damm|ufer|berg|hof|heide|kamp|feld|bach|tal|winkel|bühl|rain|graben|steg|pfad|chaussee|"
    r"straat|laan|plein|dijk|kade|gracht|steeg|singel|dreef|pad|baan|steenweg|hoeve|veld|"
    r"gässli|matt|acher|halde|acker|"
    r"vej|vei|veien|vegen|gade|gate|gata|gatan|väg|vägen|allé|alle|bakke|bakken|backe|backen|"
    r"toft|toften|vænge|vænget|gård|gaard|plads|torv|torg|torget|sti|stien|stig|stigen|gränd|mark|marken|"
    r"tie|katu|kuja|polku|raitti|väylä|tori|aukio|ranta|mäki|tila|"
    r"utca|út|tér|köz|ulica|cesta|brdo|put|trg|park)"
)
_STREET_SUFFIX_CI = r"(?i:" + _STREET_SUFFIX + r")"
_STREET_PREFIX_CI = (
    r"(?i:rue|avenue|av\.|boulevard|bd\.|chemin|route|allée|place|impasse|chaussée|lieu[\-\s]dit|lieudit|hameau|quartier|domaine|cours|montée|traverse|lotissement|"
    r"via|viale|piazza|piazzale|corso|vicolo|largo|contrada|c\.da|località|loc\.|strada|str\.|s\.da|frazione|fraz\.|borgo|"
    r"bulevardul|șoseaua|soseaua|calea|aleea|ul\.|ulica|calle|carrer|rua|estrada|al\.|nám\.|třída|"
    r"вул\.|вулиця|ул\.|улица|просп\.|проспект|пр-т|пров\.|провулок|пер\.|бул\.|пл\.|площа|площадь|шосе|шоссе)"
)

_CITY_PREFIX = (
    r"(?:Bad|St\.?|Sankt|Sint|San|Santa|Santo|Den|De|Het|Nieuw|Oud|Saint|Sainte|Le|La|Les|"
    r"Groß|Gross|Klein|Alt|Neu|Ober|Unter|Nieder|Hohen|Schloss|Kloster|Burg|Markt|Ruvo|Nørre|Sønder|Vester|Øster)"
)
_CITY_CONN = (
    r"(?:am|an\s+der|an\s+dem|im|in\s+der|in|bei|ob\s+der|ob|op|"
    r"aan\s+de[nm]?|aan\s+het|aan|sur|de\s+la|de|den|der|van|le|la|les|vor|unter|auf|di|del|della|sul|sulla)"
)
_CITY_PAT = (
    rf"(?:(?:{_CITY_PREFIX})[ \t]+[{_UC}][{_AL}\-']{{1,26}}|[{_UC}][{_AL}\-']{{1,28}})"
    rf"(?:(?:[ \t]*-[ \t]*|[ \t]+{_CITY_CONN}[ \t]+)[{_UC}][{_AL}\-']{{1,24}}){{0,3}}"
    rf"(?:[ \t]+(?:\([A-Z]{{2}}\)|[A-Z]{{2}}(?![{_AL}])))?"
)
_RURAL_STREET_PRE = (
    r"(?:(?:Am|Im|An(?:\s+der|\s+dem)?|Auf(?:\s+de[mr])?|In(?:\s+der)?|"
    r"Zu[mr]|Bei(?:\s+der)?|Vor(?:\s+de[mr])?|Unter(?:\s+de[mr])?|Hinter(?:\s+de[mr])?)\s+)?"
)

_PC_PREFIX = r"(?:(?:DK|SE|NO|FI|DE|AT|CH|NL|BE|LU|FR|IT|ES|PT|PL|CZ|SK|HU|HR|SI|BA|RS|RO|BG|EE|LV|LT|D|A|B|F|I|L|N|S)-)?"
_PC_CORE = r"(?:\d{4}[ \t]?[A-Z]{2}(?![A-Za-z])|\d{3}[ \t]\d{2}|\d{2}-\d{3}|\d{4}-\d{3}|\d{4,6})"
_PC_PAT = rf"{_PC_PREFIX}{_PC_CORE}"

# Optional intermediate hamlet/locality line (e.g. "Hjortdalvej 227\nVester Svenstrup\nDK-9690 Fjerritslev")
_OPT_LOCALITY_LINE = rf"(?:(?:\n[{_UC}][{_AL}\- ]{{2,30}}\n)|(?:\s*\([^\n()]{{2,40}}\)[ \t]*,?[ \t]*\n?))?"

_HOUSE_NO = r"(?:[ \t]*,?[ \t]*(?:s\.?n\.?c\.?|(?:n\.?[ \t]*)?\d{1,4}(?:[ \t]?[-/][ \t]?\d{1,4})?(?:[ \t]?[a-zA-Z])?))"

STREET_ADDR_RE = re.compile(
    rf"(?P<street>"
    rf"(?:[{_UC}][{_AL}.\-']{{1,32}}(?:[ \-]+[{_AL}.\-']{{1,24}}){{0,3}}(?:[ \-]*{_STREET_SUFFIX_CI})"
    rf"|{_STREET_PREFIX_CI}[ \t]+(?:(?:de\s+la|de\s+l'|des|du|de|d'|della|dello|dei|del)[ \t]*)?[{_UC}][{_AL}.\-']{{1,32}}(?:[ \-]+[{_AL}.\-']{{1,24}}){{0,4}})"
    rf"{_HOUSE_NO}?"
    rf")"
    rf"(?:[ \t]*[,;|·•–\-]?[ \t]*\n?|[ \t]+){_OPT_LOCALITY_LINE}"
    rf"(?P<pc>{_PC_PAT})"
    rf"(?:[ \t]+|[ \t]*\n[ \t]*)"
    rf"(?P<city>{_CITY_PAT})",
    re.U,
)

LEADING_STREET_LABEL_RE = re.compile(
    r"^(?:kontakt|contact|adresse|anschrift|standort|anfahrt|impressum|bezoekadres|adres|adresa|"
    r"besuch|besuchen|abholung|verkauf|filiale|geschlossen|geöffnet|openingstijden|öffnungszeiten|"
    r"sede\s+frantoio|sede\s+legale|sede|stabilimento|dove\s+siamo|address)\s*[:.]?\s+",
    re.I,
)

# Rural Bauerschaft / hamlet / Nordic farm address without street suffix
RURAL_ADDR_RE = re.compile(
    rf"(?<![{_AL}0-9\-])"
    rf"(?P<street>{_RURAL_STREET_PRE}[{_UC}][{_LC}\-']{{2,28}}(?:[ \t]+(?:am|an|im|in|bei|auf|der|den|de|van)?[ \t]*[{_UC}][{_LC}\-']{{2,24}})?(?:[ \t]+\d{{1,4}}(?:[ \t]?[a-zA-Z])?)?)"
    rf"(?:[ \t]*[,;|·•–\-]?[ \t]*\n?|[ \t]+){_OPT_LOCALITY_LINE}"
    rf"(?P<pc>{_PC_PAT})"
    rf"(?:[ \t]+|[ \t]*\n[ \t]*)"
    rf"(?P<city>{_CITY_PAT})",
    re.U,
)

RURAL_STREET_STOP_RE = re.compile(
    r"^(?:tel|telefon|fax|mobil|e-?mail|website|uhr|montag|dienstag|mittwoch|donnerstag|freitag|samstag|sonntag|"
    r"januar|februar|märz|april|mai|juni|juli|august|september|oktober|november|dezember|"
    r"ab|bis|vom|zum|zur|der|die|das|und|oder|nur|mit|für|bei|nach|seit|über|unter|"
    r"gmbh|gbr|kg|ag|ohg|ug|ev|bv|nv|aps|oy|ab|as|srl|spa|hof|hofladen|ferme|boerderij|"
    r"kontakt|contact|adresse|adres|adresa|impressum|copyright|cvr|vat|iva|sede|stabilimento)\b",
    re.I,
)

# Temporary vacation / holiday closure notice with explicit date range (DD.MM.YYYY - DD.MM.YYYY)
VACATION_NOTICE_RE = re.compile(
    r"(?:urlaub|betriebsferien|betriebsurlaub|winterpause|sommerpause|vakantie|verlof|congés?|"
    r"(?:hofladen|laden|winkel|geschäft)\s+(?:ist|bleibt|is)\s+(?:geschlossen|gesloten))"
    r"[^.!?\n]{0,80}?"
    r"(?:vom|von|ab|van|vanaf|du|from)?\s*"
    r"(?P<d1>\d{1,2}\.\d{1,2}\.(?:\d{2,4})?)"
    r"\s*(?:bis|tot|au|to|[-–—])\s*(?:einschließlich\s+|inkl\.?\s+)?"
    r"(?P<d2>\d{1,2}\.\d{1,2}\.(?:\d{2,4})?)",
    re.I,
)

VERBAL_CLOSURE_RE = re.compile(
    rf"(?:hofladen|laden|winkel|geschäft|wir|wij)\s+(?:ist|bleibt|sind|is|zijn)\s+"
    rf"(?:(?:ab|seit|vanaf|van)\s+(?:weihnachten|kerst|neujahr|\d{{1,2}}\.?\s*(?:{_MONTH_ALT}))\s+)?"
    rf"(?:(?:im\s+)?urlaub|geschlossen|gesloten|in\s+betriebsferien|in\s+winterpause)"
    rf"[^.!?\n]{{0,70}}?"
    rf"(?:(?:öffnet|oeffnet|öffnen|wieder\s+(?:geöffnet|offen|da|open)|bis|tot)\s+(?:wieder\s+)?(?:am|ab|op)?\s*)"
    rf"(?P<reopen>\d{{1,2}}\.?\s*(?:{_MONTH_ALT})(?:\s+\d{{4}})?|\d{{1,2}}\.\d{{1,2}}\.(?:\d{{2,4}})?)",
    re.I,
)

CITY_STOPWORDS = {
    "tel", "telefon", "fon", "phone", "tél", "gsm", "mobil", "handy", "fax", "puh", "tlf",
    "mail", "e-mail", "email", "web", "http", "https", "www", "info", "home", "cvr", "p.iva",
    "montag", "dienstag", "mittwoch", "donnerstag", "freitag", "samstag", "sonntag",
    "täglich", "geöffnet", "geschlossen", "öffnungszeiten", "impressum", "datenschutz",
    "kontakt", "contact", "besuch", "hofladen", "automat", "verkaufsautomat", "flossomat",
    "deutschland", "germany", "niederlande", "netherlands", "belgien", "österreich", "schweiz",
    "italy", "italia", "danmark", "denmark", "sverige", "sweden", "norge", "norway",
    "suomi", "finland", "france", "bih", "republika", "srpska", "sardegna", "sardinia",
    "україна", "украина", "молдова", "moldova", "românia", "romania", "българия", "bulgaria",
    "polska", "česko", "slovensko", "magyarország", "hrvatska", "slovenija", "srbija",
    "eesti", "latvija", "lietuva", "ελλάδα", "тел", "телефон", "графік", "контакти", "viber", "email",
}


def _clean_phone_candidate(raw: str) -> str | None:
    s = urllib.parse.unquote(str(raw or "")).strip()
    s = re.sub(r"^tel:\s*", "", s, flags=re.I)
    s = re.sub(r"^\(\+(\d{1,3})\)", r"+\1", s)  # (+39) 327 ... -> +39 327 ...
    s = re.sub(r"\(0\)", "", s)
    s = re.sub(r"[–—]", "-", s)
    s = re.sub(r"[^\d+\s/\-()]", "", s).strip()
    digits = re.sub(r"\D", "", s)
    if not (7 <= len(digits) <= 15):
        return None
    if re.match(r"^\d{2}\.\d{2}\.\d{4}$", raw.strip()):
        return None
    if len(set(digits)) <= 2:
        return None
    s = re.sub(r"\s*-\s*", "-", s)
    s = re.sub(r"\s+", " ", s).strip(" -/()")
    if s.count(")") > s.count("("):
        s = s.rstrip(")")
    return s if len(s) >= 7 else None


def _iter_jsonld_nodes(raw_html: str) -> list[dict[str, Any]]:
    nodes_out: list[dict[str, Any]] = []
    if not raw_html:
        return nodes_out
    blocks = re.findall(r'<script[^>]+type=["\']application/ld\+json["\'][^>]*>(.*?)</script>', raw_html, flags=re.I | re.S)
    for blk in blocks:
        try:
            obj = json.loads(blk.strip())
        except Exception:
            continue
        items = obj if isinstance(obj, list) else [obj]
        for n in items:
            if isinstance(n, dict):
                if isinstance(n.get("@graph"), list):
                    nodes_out.extend([g for g in n["@graph"] if isinstance(g, dict)])
                else:
                    nodes_out.append(n)
    return nodes_out


def extract_phone_from_text(text: str, raw_html: str = "") -> str | None:
    """Extract best phone number, preferring Shop/Cantina/Frantoio numbers over Office/Ufficio numbers."""
    candidates: list[tuple[int, str]] = []
    seen_digits: set[str] = set()
    partner_m = PARTNER_LIST_START_RE.search(text)
    partner_cut = partner_m.start() if partner_m else None

    def _add_cand(raw_val: str, base_score: int, context: str = "") -> None:
        cleaned = _clean_phone_candidate(raw_val)
        if not cleaned:
            return
        digs = re.sub(r"\D", "", cleaned)
        score = base_score
        if context:
            if PHONE_SHOP_CUE_RE.search(context):
                score += 30
            if PHONE_OFFICE_CUE_RE.search(context):
                score -= 25
        if digs in seen_digits:
            for idx, (old_sc, old_val) in enumerate(candidates):
                if re.sub(r"\D", "", old_val) == digs and score > old_sc:
                    candidates[idx] = (score, cleaned)
            return
        seen_digits.add(digs)
        candidates.append((score, cleaned))

    for node in _iter_jsonld_nodes(raw_html):
        tel = node.get("telephone")
        if isinstance(tel, list) and tel:
            for t in tel:
                if isinstance(t, str):
                    _add_cand(t, 50)
        elif isinstance(tel, str):
            _add_cand(tel, 50)

    if raw_html:
        for m in TEL_LINK_RE.finditer(raw_html):
            before = raw_html[max(0, m.start() - 80): m.start()]
            if re.search(r"(?:tele)?fax", before, re.I):
                continue
            _add_cand(m.group(1), 40, before)

    for m in LABELED_PHONE_RE.finditer(text):
        before = text[max(0, m.start() - 60): m.start()]
        if FAX_BEFORE_RE.search(before):
            continue
        ctx_str = text[max(0, m.start() - 60): m.start() + 25]
        base_sc = 35
        if partner_cut is not None and m.start() > partner_cut and not PHONE_SHOP_CUE_RE.search(ctx_str):
            base_sc -= 60
        _add_cand(m.group(1), base_sc, ctx_str)

    # Fallback: clean unlabeled European phone right after an address, contact heading, or email
    unlabeled_re = re.compile(
        r"(?<!\d)("
        r"(?:\(\+\d{1,3}\)|\+\d{1,3})(?:[\s./\-()]+\d{1,10}){1,5}"
        r"|\+\d{7,14}"
        r"|0\d{2,4}\s?/\s?\d{4,8}"
        r"|0\d{2,3}\s*-\s*\d{2,4}(?:\s+\d{2,4}){1,2}"
        r"|0\d{2,3}\s*-\s*\d{5,8}"
        r"|06[\s\-]\d{8}"
        r"|01[567]\d[\s/\-]?\d{7,8}"
        r"|0\d(?:[\s.\-]\d{2}){4}"
        r"|0\d{2,4}\s+\d{3,4}(?:\s+\d{2,4}){1,2}"
        r"|0\d{2,4}[\s/\-]\d{2,4}[\s\-]\d{2,4}(?:[\s\-]\d{1,4})?"
        r"|04\d{2}\s\d{2,3}\s\d{2,3}"
        r"|0\s?\d{2,3}\s?\d\s*[\-–—/]\s*\d(?:[\s\-–—]?\d){5,8}"
        r")(?!\d)"
    )
    windows: list[tuple[int, str, str]] = []
    for hm in ADDRESS_HEADING_RE.finditer(text):
        windows.append((hm.end(), text[max(0, hm.start() - 30): hm.end()], text[hm.end(): hm.end() + 320]))
    for bm in BY_APPOINTMENT_RE.finditer(text):
        windows.append((bm.end(), text[max(0, bm.start() - 30): bm.end()], text[bm.end(): bm.end() + 90]))
    for am in STREET_ADDR_RE.finditer(text):
        windows.append((am.end(), text[max(0, am.start() - 60): am.start()], text[am.end(): am.end() + 160]))
    for rm in RURAL_ADDR_RE.finditer(text):
        windows.append((rm.end(), text[max(0, rm.start() - 60): rm.start()], text[rm.end(): rm.end() + 160]))
    for em in re.finditer(r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}", text):
        w_start = max(0, em.start() - 260)
        windows.append((w_start, text[w_start: em.start()], text[w_start: em.end() + 160]))
    for win_pos, hdr_ctx, win in windows:
        for um in unlabeled_re.finditer(win):
            before = win[max(0, um.start() - 45): um.start()]
            if FAX_BEFORE_RE.search(before):
                continue
            ctx_str = f"{hdr_ctx} {before}"
            base_sc = 20
            if partner_cut is not None and (win_pos + um.start()) > partner_cut and not PHONE_SHOP_CUE_RE.search(ctx_str):
                base_sc -= 60
            _add_cand(um.group(1), base_sc, ctx_str)

    valid_cands = [c for c in candidates if c[0] > -35]
    if not valid_cands:
        return None
    valid_cands.sort(key=lambda kv: kv[0], reverse=True)
    return valid_cands[0][1]


def _normalize_postcode(pc_raw: str) -> str:
    pc = re.sub(r"\s+", " ", pc_raw.strip().upper())
    pc = re.sub(r"^(?:DK|SE|NO|FI|DE|AT|CH|NL|BE|LU|FR|IT|ES|PT|PL|CZ|SK|HU|HR|SI|BA|RS|RO|BG|EE|LV|LT|D|A|B|F|I|L|N|S)-", "", pc)
    return pc.strip()


def _postcode_matches_country(pc: str, country: str) -> bool:
    c = (country or "").upper()
    pc_clean = _normalize_postcode(pc)
    if c in ("DE", "FR", "IT", "ES", "FI", "HR", "EE", "LT", "RS", "BA", "ME", "UA"):
        return bool(re.fullmatch(r"\d{5}", pc_clean))
    if c == "NL":
        return bool(re.fullmatch(r"\d{4}\s?[A-Z]{2}", pc_clean))
    if c == "PL":
        return bool(re.fullmatch(r"\d{2}-\d{3}", pc_clean))
    if c == "PT":
        return bool(re.fullmatch(r"\d{4}-\d{3}", pc_clean))
    if c in ("CZ", "SK", "SE", "GR"):
        return bool(re.fullmatch(r"\d{3}\s?\d{2}", pc_clean))
    if c in ("BE", "LU", "AT", "CH", "DK", "NO", "HU", "SI", "BG", "LV", "MK", "AL", "CY", "MD"):
        return bool(re.fullmatch(r"\d{4}", pc_clean))
    if c == "RO":
        return bool(re.fullmatch(r"\d{6}", pc_clean))
    if c == "IS":
        return bool(re.fullmatch(r"\d{3}", pc_clean))
    return bool(re.fullmatch(r"(?:\d{4}\s?[A-Z]{2}|\d{2}-\d{3}|\d{4}-\d{3}|\d{3}\s?\d{2}|\d{4,6})", pc_clean))


def _trim_city_tail(city_raw: str, country: str = "") -> str:
    tokens = city_raw.strip().split()
    kept: list[str] = []
    for tok in tokens:
        clean_tok = tok.rstrip(".,:;|")
        low = clean_tok.lower().strip("()")
        if low in CITY_STOPWORDS:
            break
        kept.append(clean_tok)
    # Normalize trailing ALL-CAPS Finnish municipality tail (e.g. "Ylämylly LIPERI" -> "Ylämylly")
    if len(kept) >= 2 and kept[-1].isupper() and len(kept[-1]) >= 4 and kept[-1].isalpha():
        kept = kept[:-1]
    # Preserve Italian 2-letter province code cleanly as "(SS)" if written bare "SS"
    if (country or "").upper() == "IT" and len(kept) >= 2 and re.fullmatch(r"[A-Z]{2}", kept[-1]):
        kept[-1] = f"({kept[-1]})"
    return " ".join(kept).strip(" ,;-|")


def _extract_nearby_phone(segment: str, pos_end: int) -> str | None:
    tail = segment[pos_end: pos_end + 180]
    for m in LABELED_PHONE_RE.finditer(tail):
        if FAX_BEFORE_RE.search(tail[max(0, m.start() - 40): m.start()]):
            continue
        cleaned = _clean_phone_candidate(m.group(1))
        if cleaned:
            return cleaned
    for um in re.finditer(r"(?<!\d)((?:\(\+\d{1,3}\)|\+\d{1,3})(?:[\s./\-()]+\d{1,10}){1,5}|\+\d{7,14})(?!\d)", tail):
        if FAX_BEFORE_RE.search(tail[max(0, um.start() - 40): um.start()]):
            continue
        cleaned = _clean_phone_candidate(um.group(1))
        if cleaned:
            return cleaned
    return None


def _clean_street_candidate(street_raw: str) -> str:
    street = re.sub(r"\s+", " ", street_raw).strip(" ,;|–-")
    street = re.sub(r",\s*(s\.?n\.?c\.?)\b", r", \1", street, flags=re.I)
    while True:
        trimmed = LEADING_STREET_LABEL_RE.sub("", street).strip()
        if trimmed == street:
            break
        street = trimmed
    return street.strip(" ,;|–-")


def _collect_address_candidates(text: str, raw_html: str = "", country: str = "") -> list[dict[str, Any]]:
    """Collect and score all plausible addresses on the page (handles shop vs legal HQ and multi-branch pages)."""
    cands: list[dict[str, Any]] = []
    seen_keys: set[str] = set()

    def _add(street: str, pc: str, city: str, score: int, nearby_phone: str | None = None) -> None:
        street = _clean_street_candidate(street)
        pc_norm = _normalize_postcode(pc) if pc else ""
        city_clean = _trim_city_tail(city, country=country)
        if not street or len(street) < 4 or len(street) > 80:
            return
        if not city_clean or len(city_clean) < 2 or len(city_clean) > 50:
            return
        if pc_norm and country and not _postcode_matches_country(pc_norm, country):
            return
        city_part = " ".join(x for x in (pc_norm, city_clean) if x)
        formatted = f"{street}, {city_part}" if city_part else street
        dedup_key = f"{street.lower()}|{pc_norm}|{city_clean.lower()}"
        if dedup_key in seen_keys:
            for existing in cands:
                if existing["_key"] == dedup_key:
                    if score > existing["_score"]:
                        existing["_score"] = score
                    if nearby_phone and not existing.get("phone"):
                        existing["phone"] = nearby_phone
            return
        seen_keys.add(dedup_key)
        entry: dict[str, Any] = {
            "street": street,
            "postcode": pc_norm,
            "city": city_clean,
            "formatted": formatted,
            "_score": score,
            "_key": dedup_key,
        }
        if nearby_phone:
            entry["phone"] = nearby_phone
        cands.append(entry)

    # 1. Schema.org JSON-LD address
    for node in _iter_jsonld_nodes(raw_html):
        addr = node.get("address")
        if isinstance(addr, list) and addr:
            addr = addr[0]
        if isinstance(addr, dict):
            street = str(addr.get("streetAddress") or "").strip()
            pc = str(addr.get("postalCode") or "").strip()
            city = str(addr.get("addressLocality") or "").strip()
            tel = node.get("telephone")
            tel_clean = _clean_phone_candidate(tel[0] if isinstance(tel, list) and tel else tel) if tel else None
            if street and city:
                _add(street, pc, city, 70, nearby_phone=tel_clean)

    partner_m = PARTNER_LIST_START_RE.search(text)
    partner_cut = partner_m.start() if partner_m else None

    # 2. Scan street addresses and rural/hamlet addresses across full text
    def _scan_with_regex(regex: re.Pattern[str], base_score: int, check_rural_stop: bool) -> None:
        for m in regex.finditer(text):
            before = text[max(0, m.start() - 120): m.start()]
            if AGENCY_OR_LEGAL_BEFORE_RE.search(before):
                continue
            street = _clean_street_candidate(m.group("street"))
            if not street:
                continue
            if re.match(r"^(?:tel|telefon|fax|mobil|e-?mail|website|uhr|montag|dienstag|mittwoch|donnerstag|freitag|samstag|sonntag)\b", street, re.I):
                continue
            if check_rural_stop and RURAL_STREET_STOP_RE.search(street):
                continue
            score = base_score
            if re.search(r"(?:\d|s\.?n\.?c\.?)", street, re.I):
                score += 10
            if ADDRESS_HEADING_RE.search(before[-80:]):
                score += 15
            if SHOP_ADDR_CUE_RE.search(before[-90:]):
                score += 40
            if LEGAL_HQ_CUE_RE.search(before[-90:]):
                score -= 55
            elif re.search(r"(?:società\s+agricola|impresa\s+individuale)", before[-90:], re.I) and not SHOP_ADDR_CUE_RE.search(before[-90:]):
                score -= 25
            after_short = text[m.end(): m.end() + 70]
            if re.search(r"(?:p\.?\s*iva|partita\s+iva|codice\s+rea|c\.f\.)", after_short, re.I) and not SHOP_ADDR_CUE_RE.search(before[-90:]):
                score -= 20
            if partner_cut is not None and m.start() > partner_cut and not SHOP_ADDR_CUE_RE.search(before[-90:]):
                score -= 70

            nearby_phone = _extract_nearby_phone(text, m.end())
            _add(street, m.group("pc"), m.group("city"), score, nearby_phone=nearby_phone)

    _scan_with_regex(STREET_ADDR_RE, base_score=45, check_rural_stop=False)
    _scan_with_regex(RURAL_ADDR_RE, base_score=30, check_rural_stop=True)

    # 3. Fallback: reversed European footer format "48465 Samern · Am Esch 12"
    rev_re = re.compile(
        rf"(?<!\d)(?P<pc>{_PC_PAT})\s+(?P<city>{_CITY_PAT})\s*[·•,|/\-]\s*"
        rf"(?P<street>{_RURAL_STREET_PRE}[{_UC}][{_AL}.\-]{{2,30}}\s+\d{{1,4}}(?:\s?[a-zA-Z])?)",
        re.U,
    )
    for m in rev_re.finditer(text):
        before = text[max(0, m.start() - 100): m.start()]
        if AGENCY_OR_LEGAL_BEFORE_RE.search(before):
            continue
        street = _clean_street_candidate(m.group("street"))
        if street and not RURAL_STREET_STOP_RE.search(street):
            score = 25 - (40 if LEGAL_HQ_CUE_RE.search(before[-80:]) else 0)
            if partner_cut is not None and m.start() > partner_cut and not SHOP_ADDR_CUE_RE.search(before[-80:]):
                score -= 70
            _add(street, m.group("pc"), m.group("city"), score, nearby_phone=_extract_nearby_phone(text, m.end()))

    # 4. Fallback for Italian Località/Contrada without postcode on the same line (e.g. "Località San Giuliano, 1 - Simaxis (OR)")
    if (country or "").upper() in ("", "IT"):
        it_loc_re = re.compile(
            rf"(?P<street>(?:Località|Loc\.|Contrada|C\.da|Via|Viale|Strada|S\.da|Frazione|Fraz\.)\s+"
            rf"[{_UC}][{_AL}.\-']{{1,30}}(?:\s+[{_AL}.\-']{{1,24}}){{0,3}}{_HOUSE_NO})"
            rf"\s*[-–—,]\s*"
            rf"(?P<city>[{_UC}][{_AL}\-']{{2,28}}(?:\s+[{_UC}][{_AL}\-']{{2,20}})?\s*\([A-Z]{{2}}\))",
            re.U,
        )
        for m in it_loc_re.finditer(text):
            before = text[max(0, m.start() - 100): m.start()]
            if AGENCY_OR_LEGAL_BEFORE_RE.search(before):
                continue
            score = 35 + (30 if SHOP_ADDR_CUE_RE.search(before[-80:]) else 0) - (50 if LEGAL_HQ_CUE_RE.search(before[-80:]) else 0)
            _add(m.group("street"), "", m.group("city"), score, nearby_phone=_extract_nearby_phone(text, m.end()))

    # 5. Fallback for Cyrillic UA/BG/RS/MD addresses without postcode or with "м./г./с." city prefix
    if (country or "").upper() in ("", "UA", "BG", "RS", "BA", "MK", "MD", "BY"):
        cyr_st_pre = r"(?i:вул\.?|вулиця|ул\.?|улица|просп\.?|проспект|пр-т|пров\.?|провулок|пер\.?|бул\.?|пл\.?|площа|площадь|шосе|шоссе)"
        cyr_city_pre = r"(?i:м\.|г\.|с\.|смт\.?|місто|город|село)"
        cyr_addr_1 = re.compile(
            rf"(?P<street>{cyr_st_pre}[ \t]+[А-ЯЁІЇЄҐ][а-яёіїєґА-ЯЁІЇЄҐ\-'\.]{{1,32}}(?:[ \t]+[а-яёіїєґА-ЯЁІЇЄҐ\-'\.]{{1,24}}){{0,2}}[ \t]*,?[ \t]*\d{{1,4}}(?:[-/]\d{{1,4}})?(?:[\-]?[А-Яа-яІіЇїЄєA-Za-z])?)"
            rf"(?:[ \t]*,?[ \t]*|[ \t]*,?\n[ \t]*)(?:(?P<pc>\d{{4,5}})[ \t]*,?[ \t]*)?(?:{cyr_city_pre}[ \t]*)?(?P<city>[А-ЯЁІЇЄҐ][а-яёіїєґ\-']{{2,28}})",
            re.U,
        )
        cyr_addr_2 = re.compile(
            rf"(?:(?P<pc>\d{{4,5}})[ \t]*,?[ \t]*)?{cyr_city_pre}[ \t]*(?P<city>[А-ЯЁІЇЄҐ][а-яёіїєґ\-']{{2,28}})"
            rf"[ \t]*,[ \t]*"
            rf"(?P<street>{cyr_st_pre}[ \t]+[А-ЯЁІЇЄҐ][а-яёіїєґА-ЯЁІЇЄҐ\-'\.]{{1,32}}(?:[ \t]+[а-яёіїєґА-ЯЁІЇЄҐ\-'\.]{{1,24}}){{0,2}}[ \t]*,?[ \t]*\d{{1,4}}(?:[-/]\d{{1,4}})?(?:[\-]?[А-Яа-яІіЇїЄєA-Za-z])?)",
            re.U,
        )
        for cyr_re in (cyr_addr_1, cyr_addr_2):
            for m in cyr_re.finditer(text):
                before = text[max(0, m.start() - 100): m.start()]
                if AGENCY_OR_LEGAL_BEFORE_RE.search(before):
                    continue
                score = 40 + (20 if ADDRESS_HEADING_RE.search(before[-80:]) else 0)
                if LEGAL_HQ_CUE_RE.search(before[-90:]):
                    score -= 55
                _add(m.group("street"), m.group("pc") or "", m.group("city"), score, nearby_phone=_extract_nearby_phone(text, m.end()))

    cands = [d for d in cands if d["_score"] >= 0]
    cands.sort(key=lambda d: d["_score"], reverse=True)
    cleaned_out: list[dict[str, Any]] = []
    for d in cands[:6]:
        item = {k: v for k, v in d.items() if not k.startswith("_")}
        cleaned_out.append(item)
    return cleaned_out


def extract_address_from_text(text: str, raw_html: str = "", country: str = "") -> dict[str, Any] | None:
    cands = _collect_address_candidates(text, raw_html=raw_html, country=country)
    return cands[0] if cands else None


def extract_vacation_notice(text: str) -> str | None:
    m = VACATION_NOTICE_RE.search(text)
    if m:
        d1 = m.group("d1").strip()
        d2 = m.group("d2").strip()
        return f"{d1} – {d2}"
    vm = VERBAL_CLOSURE_RE.search(text)
    if vm:
        reopen = re.sub(r"\s+", " ", vm.group("reopen")).strip()
        return f"→ {reopen}"
    return None


def extract_seasonal_note(text: str) -> str | None:
    windows: list[str] = []
    for hm in HOURS_HEADING_RE.finditer(text):
        windows.append(text[max(0, hm.start() - 30): hm.end() + 450])
    if not windows:
        if SITE_HOURS_RULE_RE.search(text):
            windows.append(text[:2500])
    for win in windows:
        m = SEASONAL_WINDOW_RE.search(win)
        if m:
            m1 = re.sub(r"\s+", " ", m.group("m1")).strip()
            m2 = re.sub(r"\s+", " ", m.group("m2")).strip()
            if m1.lower() != m2.lower():
                return f"{m1} – {m2}"
    return None


HREF_LINK_RE = re.compile(r'<a\b[^>]*\bhref\s*=\s*["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', re.I | re.S)
IFRAME_SRC_RE = re.compile(r'<iframe\b[^>]*\bsrc\s*=\s*["\']([^"\'#]+)["\'][^>]*>', re.I)

# Trusted external live-inventory portals used by farm vending machines (strictly SSRF-validated before fetch)
TRUSTED_VENDING_STOCK_DOMAINS = (
    "selfservice.sisoft.nl",
)


def _is_trusted_vending_stock_host(host: str) -> bool:
    h = _to_idna_host(host).removeprefix("www.")
    return bool(h and any(h == dom or h.endswith("." + dom) for dom in TRUSTED_VENDING_STOCK_DOMAINS))
SUBPAGE_ASSET_EXT_RE = re.compile(r"\.(?:pdf|jpg|jpeg|png|webp|gif|svg|zip|mp4|mp3|doc|docx|xls|xlsx|ics)(?:\?|$)", re.I)

SUBPAGE_PRIORITY_PATTERNS: list[tuple[int, str, re.Pattern[str]]] = [
    (100, "hours", re.compile(r"(öffnungszeit|oeffnungszeit|openingstijd|opening[\s\-_]*hours|horaires|åbningstider|öppettider|åpningstider|aukioloajat|orari|nyitvatart|nyitva[\s\-_]*tart|schlachttermin|verkaufstermin|termine|графік|график|час[\s\-_]*робот|режим[\s\-_]*робот|program|orar|godziny|oteviraci|otvaracie|radno[\s\-_]*vr|работно[\s\-_]*време|lahtioleku|darba[\s\-_]*laik|darbo[\s\-_]*laik|horario|horário|ωραριο)", re.I)),
    (96, "stores", re.compile(r"(nasze[\s\-_]*sklepy|/sklepy\b|/stores\b|sklep[\s\-_]*stacjonarn|punkt[y]?[\s\-_]*sprzeda[zż]|verkaufsstelle|einzelhandel|bezugsquell|wo[\s\-_]*kaufen|/retail\b|unsere[\s\-_]*l[aä]den|onze[\s\-_]*winkels|nos[\s\-_]*boutiques|punti[\s\-_]*vendita|prodejn[ay]|predajn[ea])", re.I)),
    (92, "shop", re.compile(r"(hofladen|hofmarkt|biomarkt|bio[\-_]?markt|bauernladen|bauernmarkt|land[\-_]?la?edchen|boerderijwinkel|ab[\s\-_]*hof|direktverkauf|verkauf|verkoop|waar[\s\-_]*te[\s\-_]*koop|bestell|liefer|abholung|automat|regiomat|besøg[\s\-_]*butik|/butik\b|gårdbutik|gårdsbutik|gårdsbutikk|tilamyymälä|suoramyynti|boutique|spaccio|wine[\s\-_]*shop|vendita[\s\-_]*diretta|крамниц|лавк|магазин|продаж|замовлен|доставк|magazin|vanzar|vânzar|sklep|prodej|predaj|mintabolt|pincebolt|f[oő]zdebolt|s[oö]rbolt|web[aá]ruh[aá]z|trgovin|tienda|loja|pood|veikals|parduotuv)", re.I)),
    (88, "tasting_visit", re.compile(r"(degustacij|degustacj|degustaz|dégustation|degustar|tasting|verkostung|weinprobe|proeverij|poset|visit|besuch|bezoek|дегустац|экскурс|екскурс|посещ|визит|візит|kóstol|kostol|taproom|s[oö]r[oö]z[oő]|f[oő]zde|l[aá]togat[aá]s|ochutnávk)", re.I)),
    (86, "products", re.compile(r"(tuotteet|produits|épicerie|epicerie|feinkost|delikatessen|dispensa|prodotti|produse|produkty|productos|produtos|proizvodi|izdelki|termékek|tooted|produktai|προϊόντα|sortiment|produkte|produktübersicht|waren|angebot|unsere[\s\-_]*produkt|unser[\s\-_]*angebot|spezialität|spezialitaet|erzeugnisse|einkaufen|preise|preisliste|bestand|lagerbestand|automatenbestand|vorrat|schwein|geflügel|gefluegel|hühner|huehner|fleisch|rind|obst|gemüse|gemuese|käse|kaese|milch|eier|honig|wurst|backwaren|kartoffel|spargel|erdbeer|direktvermarktung|продукц|товар|асортимент|каталог|прайс|ціни|цены)", re.I)),
    (84, "menu_gastro", re.compile(r"(speisekarte|tageskarte|frühstück|fruehstueck|buffet|büfett|büffet|brunch|restaurant|gastronomie|hofcaf[eé]?|bauerncaf[eé]?|küche|kueche|gaststätte|gaststaette|/menu\b|/menue?\b|eetcaf[eé]?|ristorante)", re.I)),
    (82, "accommodation", re.compile(r"(ubytov[aá]n|penzi[oó]n|nocleh|hostel|apartm[aá]n|ferienwohnung|fewo|ferienhaus|gästezimmer|gaestezimmer|gästehaus|gaestehaus|übernacht|uebernacht|overnacht|vakantiewoning|gastenverblijf|camperplaats|wohnmobil|gite|gîte|chambres|hebergement|hébergement|alloggi|pernottamento|nocleg|agroturystyk|szallas|szállás|cazare|pensiune|smjestaj|smještaj|smestaj|smeštaj|accommodation|lodging|guesthouse|farm[\-_]?stay|/stay\b|/rooms\b|/hotel\b|/pension\b|проживан|ночлег)", re.I)),
    (80, "contact", re.compile(r"(kontakt|contact|contatti|contacte|contacto|dove[\s\-_]*siamo|ota[\s\-_]*yhteyttä|yhteystiedot|hitta[\s\-_]*hit|find[\s\-_]*os|anfahrt|standort|adresse|adres|adresa|kapcsolat|el[eé]rhet[oő]s[eé]g|контакт|адрес|як[\s\-_]*знайти|как[\s\-_]*найти|unde[\s\-_]*ne|kontaktai|kontakti|επικοινων)", re.I)),
    (65, "legal_contact", re.compile(r"(impressum|mentions[\s\-_]*l[eé]gales|colofon|imprint)", re.I)),
    (40, "about", re.compile(r"(over[\s\-_]*ons|über[\s\-_]*uns|ueber[\s\-_]*uns|om[\s\-_]*os|про[\s\-_]*нас|о[\s\-_]*нас|despre|o[\s\-_]*nas|o[\s\-_]*nás|rólunk|o[\s\-_]*nama|за[\s\-_]*нас|meist|par[\s\-_]*mums|apie[\s\-_]*mus|sobre[\s\-_]*nos|about)", re.I)),
]


def _same_site_host(base_host: str, cand_host: str) -> bool:
    b = _to_idna_host(base_host).removeprefix("www.")
    c = _to_idna_host(cand_host).removeprefix("www.")
    return bool(b and c and (b == c or c.endswith("." + b) or b.endswith("." + c)))


def find_contact_subpage_urls(
    base_url: str,
    raw_html: str,
    max_urls: int = MAX_SUBPAGES,
    need_products: bool = False,
    need_gastro: bool = False,
    need_accommodation: bool = False,
    need_address: bool = False,
    need_hours: bool = False,
) -> list[str]:
    """Pick up to `max_urls` best same-domain subpages, prioritizing product/menu pages when needed."""
    if not raw_html:
        return []
    base_parsed = urllib.parse.urlparse(base_url)
    base_host = (base_parsed.hostname or "").lower()
    base_norm = base_url.rstrip("/")

    scored: list[tuple[int, str, str]] = []
    seen: set[str] = set()

    raw_candidates: list[tuple[str, str]] = [
        (m.group(1), m.group(2)) for m in HREF_LINK_RE.finditer(raw_html)
    ]
    for im in IFRAME_SRC_RE.finditer(raw_html):
        raw_candidates.append((im.group(1), "iframe bestand"))

    for raw_href_in, raw_label in raw_candidates:
        raw_href = html_lib.unescape(raw_href_in).strip()
        if not raw_href or raw_href.startswith(("mailto:", "tel:", "javascript:", "data:")):
            continue
        abs_url = urllib.parse.urljoin(base_url, raw_href).split("#", 1)[0]
        if not abs_url or abs_url.rstrip("/") == base_norm or abs_url in seen:
            continue
        seen.add(abs_url)

        parsed = urllib.parse.urlparse(abs_url)
        if parsed.scheme.lower() not in ("http", "https"):
            continue
        cand_host = parsed.hostname or ""
        is_vending_portal = _is_trusted_vending_stock_host(cand_host)
        if not _same_site_host(base_host, cand_host) and not is_vending_portal:
            continue
        if SUBPAGE_ASSET_EXT_RE.search(parsed.path or ""):
            continue
        if should_skip_url(abs_url):
            continue

        if is_vending_portal:
            scored.append((120, "vending_stock", abs_url))
            continue

        link_text = re.sub(r"<[^>]+>", " ", raw_label)
        link_text = html_lib.unescape(link_text)
        haystack = f"{parsed.path} {link_text}"
        if re.search(r"(datenschutz|privacy|cookie|widerruf|agb|login|cart|warenkorb|checkout|wp-admin|handelsbetingelser|villkor|regulamin|polityka|zwrot|reklamacj|koszyk|logowanie|rejestracja|moje[\-_]?konto|rodo|gdpr|cgv|obchodni[\-_]?podminky|obchodne[\-_]?podmienky|rezept|recipe|recept|recette|ricett|przepis|рецепт|kochtipp|kuechentipp|küchentipp|zubereitung|ratgeber|lexikon|pilzlexikon|karriere|stellenangebot|/jobs\b|/archive|/archives|/архів|/архив|/tag/|/category/|/author/|/blog/|/news/|/novyny/|/novosti/|/stiri/|/feed)", haystack, re.I):
            continue

        best_pts = 0
        best_bucket = ""
        for pts, bucket, pat in SUBPAGE_PRIORITY_PATTERNS:
            if pat.search(haystack):
                eff_pts = pts
                if need_products and bucket == "products":
                    eff_pts += 30  # 116: guarantees product catalog beats hours/contact when homepage has no products
                elif need_products and bucket == "shop":
                    eff_pts += 15  # 107
                if need_hours and bucket == "hours":
                    eff_pts += 20  # 120: guarantees opening hours page is always crawled when hours are missing
                elif need_hours and bucket == "stores":
                    eff_pts += 18  # 114: guarantees PrestaShop "Nasze sklepy" / "/stores" is crawled for hours
                elif need_hours and bucket == "tasting_visit":
                    eff_pts += 16  # 104: guarantees winery/brewery taproom & visit page is crawled for hours
                elif need_hours and bucket == "contact":
                    eff_pts += 12  # 92: ensures contact/kapcsolat page is crawled when hours are missing
                if need_gastro and bucket == "menu_gastro":
                    eff_pts += 25  # 109: guarantees restaurant/buffet menu is checked
                if need_accommodation and bucket == "accommodation":
                    eff_pts += 25  # 107: guarantees lodging/ubytovani/ferienwohnung subpage is checked
                if need_address and bucket == "contact":
                    eff_pts += 15  # 95: guarantees contact/anfahrt/standort beats generic about pages
                elif need_address and bucket == "legal_contact":
                    eff_pts += 20  # 85: guarantees impressum is checked when address is missing
                if eff_pts > best_pts:
                    best_pts = eff_pts
                    best_bucket = bucket
        if best_pts > 0:
            scored.append((best_pts, best_bucket, abs_url))

    scored.sort(key=lambda x: x[0], reverse=True)
    picked: list[str] = []
    used_buckets: set[str] = set()
    for _, bucket, url in scored:
        if len(picked) >= max_urls:
            break
        if bucket not in used_buckets:
            picked.append(url)
            used_buckets.add(bucket)
    for _, _, url in scored:
        if len(picked) >= max_urls:
            break
        if url not in picked:
            picked.append(url)
    return picked


def find_contact_subpage_url(base_url: str, raw_html: str) -> str | None:
    """Backward-compatible helper returning the single top subpage URL."""
    urls = find_contact_subpage_urls(base_url, raw_html, max_urls=1)
    return urls[0] if urls else None


def html_to_clean_text(raw_html: str) -> str:
    """Convert HTML to clean text while preserving line breaks across block elements."""
    cleaned = re.sub(r"<(script|style|noscript|svg)[^>]*>.*?</\1>", " ", raw_html, flags=re.I | re.S)
    cleaned = re.sub(r"<br\s*/?>", "\n", cleaned, flags=re.I)
    cleaned = re.sub(
        r"</(?:p|div|li|tr|h[1-6]|section|article|header|footer|dd|dt|address|blockquote)>",
        "\n",
        cleaned,
        flags=re.I,
    )
    cleaned = re.sub(r"<[^>]+>", " ", cleaned)
    cleaned = html_lib.unescape(cleaned)
    cleaned = re.sub(r"[\u00a0\u1680\u2000-\u200a\u202f\u205f\u3000]", " ", cleaned)
    cleaned = re.sub(r"[\u200b-\u200d\ufeff\u00ad]", "", cleaned)
    lines = [re.sub(r"[ \t\r\f\v]+", " ", ln).strip() for ln in cleaned.split("\n")]
    return "\n".join(ln for ln in lines if ln)


def _has_affirmative_match(
    pattern: re.Pattern[str],
    blob: str,
    exclude_after_re: re.Pattern[str] | None = None,
    check_after_negation: bool = True,
) -> bool:
    """Return True if pattern matches without a negation cue before/after or excluded context right after."""
    for m in pattern.finditer(blob):
        before = blob[max(0, m.start() - 32): m.start()]
        before = re.split(r"[.!?\n;,]", before)[-1]
        if NEGATION_BEFORE_RE.search(before):
            continue
        after_raw = blob[m.end(): m.end() + 48]
        after_clause = re.split(r"[.!?\n;,]", after_raw)[0]
        if exclude_after_re is not None and exclude_after_re.search(after_clause):
            continue
        if check_after_negation and NEGATION_AFTER_RE.search(after_clause):
            continue
        return True
    return False


def _sentence_around_match(blob: str, start: int, end: int, matched_text: str, radius: int = 120) -> str:
    sent_start = max(0, start - radius)
    sent_end = min(len(blob), end + radius)
    left = re.split(r"[.!?\n]", blob[sent_start:start])[-1]
    right = re.split(r"[.!?\n]", blob[end:sent_end])[0]
    return f"{left} {matched_text} {right}"


def _product_match_is_third_party_only(regex: re.Pattern[str], blob: str) -> bool:
    """Return True if every match of `regex` sits inside a 'from local suppliers' sentence."""
    found_any = False
    for m in regex.finditer(blob):
        found_any = True
        sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0))
        if not RESOLD_THIRD_PARTY_CONTEXT_RE.search(sentence):
            return False
    return found_any


_RECIPE_SECTION_HEADING_RE = re.compile(
    r"^\s*(?:zutaten|zubereitung|rezept(?:e|ideen?)?|küchentipps?|kochtipps?|allergene?|nährwerte|"
    r"ingredients?|directions?|preparation|recipes?|ingrédients?|recettes?|recept(?:en)?|"
    r"składniki|przepisy|ингредиенты|рецепты|інгредієнти|рецепти)\s*:?\s*$",
    re.I | re.M,
)
_SHOP_SECTION_HEADING_RE = re.compile(
    r"^\s*(?:hofladen|sortiment|produkte|unser\s+angebot|angebot|verkauf|shop|kontakt|contact|öffnungszeiten|openingstijden|opening\s+hours|impressum)\s*:?\s*$",
    re.I | re.M,
)
_COMPOUND_MUSHROOM_RE = re.compile(
    r"(?<![^\W\d_])(?:kräuter[\-\s]?seitling\w*|kraeuter[\-\s]?seitling\w*|eierschwammerl\w*|eierpilz\w*|austernpilz\w*|austernseitling\w*|leberreischling\w*|schwefelporling\w*)(?![^\W\d_])",
    re.I,
)
_CULINARY_COMPOUND_NOISE_RE = re.compile(
    r"(?<![^\W\d_])(?:fruchtfleisch\w*|fleischersatz\w*|fleischlos\w*|fleischig\w*|kräuterbutter|kraeuterbutter|rührei\w*|spiegelei\w*|eierspeise\w*)(?![^\W\d_])",
    re.I,
)


def _match_in_recipe_section(blob: str, start: int) -> bool:
    """Detect bulleted multi-line Zutaten/Rezepte/Allergene blocks up to 500 chars before a match."""
    window = blob[max(0, start - 500): start]
    last_recipe = None
    for rm in _RECIPE_SECTION_HEADING_RE.finditer(window):
        last_recipe = rm.end()
    if last_recipe is None:
        return False
    after_recipe = window[last_recipe:]
    if _SHOP_SECTION_HEADING_RE.search(after_recipe):
        return False
    return True


def _product_match_is_recipe_or_press_noise(regex: re.Pattern[str], blob: str) -> bool:
    """Return True if every match of `regex` appears only inside recipe, baking-pairing, or press quote context."""
    found_any = False
    for m in regex.finditer(blob):
        found_any = True
        if _match_in_recipe_section(blob, m.start()):
            continue
        sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=160)
        if not RECIPE_OR_PRESS_NOISE_RE.search(sentence):
            return False
    return found_any


_ARCHIVE_LINE_RE = re.compile(
    r"^\s*(?:архів(?:и)?|архив(?:ы)?|archives?|tag|category|категорія|категория|рубрика)\b[^\n]*(?:\n\s*[^\n]{1,40})?$",
    re.I | re.M,
)


def _wine_match_is_distillate_only(regex: re.Pattern[str], blob: str) -> bool:
    """Return True if every 'wine' match on a divin/brandy/distillery page only refers to wine distillates."""
    found_any = False
    for m in regex.finditer(blob):
        found_any = True
        sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=140)
        if not DISTILLATE_WINE_NOISE_RE.search(sentence):
            return False
    return found_any


def _bread_match_is_kvass_only(regex: re.Pattern[str], blob: str) -> bool:
    """Return True if every 'bread' match appears only in kvass/fermented-drink context without bakery cues."""
    found_any = False
    for m in regex.finditer(blob):
        found_any = True
        sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=140)
        if BAKERY_CONFIRM_RE.search(sentence) or not KVASS_BREAD_NOISE_RE.search(sentence):
            return False
    return found_any


_MILK_STOUT_NOISE_RE = re.compile(
    r"(?:milk\s+stout|молочн\w*\s+стаут|milkshake\s+ipa|лактоз\w*|lactose|stout|стаут|ipa\b|пиво|beer)",
    re.I,
)
_DAIRY_CONFIRM_RE = re.compile(
    r"(?<![^\W\d_])(?:ферм\w*|молок\w*\s+від\s+кор|коров['’]?яч\w*|коровь\w*|коз['’]?яч\w*|козь\w*|сироварн\w*|сыроварн\w*|молокомат|milchtankstelle|melktap|hofladen|dairy)(?![^\W\d_])",
    re.I,
)
_APITHERAPY_TINCTURE_RE = re.compile(
    r"(?:прополіс\w*|прополис\w*|восков\w*\s+мол\w*|підмор\w*|подмор\w*|бджол\w*|пчел\w*|"
    r"лікувальн\w*|лечебн\w*|апітерап\w*|апитерап\w*|маточн\w*\s+молочк\w*|перг\w*|пилок|пыльц\w*|крапл\w*|капл\w*|екстракт\w*|экстракт\w*)",
    re.I,
)
_DISTILLERY_CONFIRM_RE = re.compile(
    r"(?<![^\W\d_])(?:винокурн\w*|дистилер\w*|дистил\w*|самогон|горілк\w*|водк\w*|коньяк|бренди|бренді|віскі|виски|джин|ром|граппа|ракия|шн?апс|distillery|brennerei|destillerie)(?![^\W\d_])",
    re.I,
)


def _milk_match_is_beer_style_only(regex: re.Pattern[str], blob: str) -> bool:
    """Return True if every 'milk' match appears only in beer/stout/lactose context without dairy cues."""
    found_any = False
    for m in regex.finditer(blob):
        found_any = True
        sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=140)
        if _DAIRY_CONFIRM_RE.search(sentence) or not _MILK_STOUT_NOISE_RE.search(sentence):
            return False
    return found_any


def _spirits_match_is_apitherapy_only(regex: re.Pattern[str], blob: str) -> bool:
    """Return True if every 'spirits' match (e.g. 'настоянки') refers only to propolis/apitherapy tinctures."""
    found_any = False
    for m in regex.finditer(blob):
        found_any = True
        sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=150)
        if _DISTILLERY_CONFIRM_RE.search(sentence) or not _APITHERAPY_TINCTURE_RE.search(sentence):
            return False
    return found_any


_TASTING_SPIRITS_NOISE_RE = re.compile(
    r"(?:"
    r"(?:bier|beer|brauerei|craft[\-\s]?bier|wein|wine)\s*(?:&|und|\+|and)\s*(?:whisky|whiskey|rum|gin|zigarre|käse|schokolade)|"
    r"(?:whisky|whiskey|rum|gin)[\s\-]+(?:tasting|verkostung|probe|event|abend|seminar)|"
    r"(?:tasting|verkostung|event|jga|junggesellenabschied|gruppenevent|firmenevent)[^.\n]{0,60}(?:whisky|whiskey|rum|gin)"
    r")",
    re.I,
)


def _spirits_match_is_tasting_only(regex: re.Pattern[str], blob: str) -> bool:
    """Return True if every 'spirits' match appears only in a tasting/event pairing without distillery cues."""
    found_any = False
    for m in regex.finditer(blob):
        found_any = True
        sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=150)
        if _DISTILLERY_CONFIRM_RE.search(sentence) or not _TASTING_SPIRITS_NOISE_RE.search(sentence):
            return False
    return found_any


def _has_onsite_restaurant(text: str) -> bool:
    """Detect an on-site farm restaurant/café while ignoring B2B 'we supply restaurants' mentions and negations."""
    for m in SITE_RESTAURANT_RE.finditer(text):
        before = text[max(0, m.start() - 32): m.start()]
        before = re.split(r"[.!?\n;,]", before)[-1]
        if NEGATION_BEFORE_RE.search(before):
            continue
        sentence = _sentence_around_match(text, m.start(), m.end(), m.group(0), radius=120)
        if RESTAURANT_B2B_NOISE_RE.search(sentence):
            continue
        return True
    return False


def _has_onsite_buffet(text: str) -> bool:
    """Detect an on-site buffet (e.g. Frühstücksbuffet / Bauernbuffet / шведский стол), skipping negations."""
    return _has_affirmative_match(SITE_BUFFET_RE, text)


def _has_onsite_accommodation(text: str) -> bool:
    """Detect on-site farm/winery accommodation (rooms, apartments, guesthouse, camper overnight) without B2B/nearby-hotel noise."""
    for m in SITE_ACCOMMODATION_RE.finditer(text):
        before = text[max(0, m.start() - 32): m.start()]
        before = re.split(r"[.!?\n;,]", before)[-1]
        if NEGATION_BEFORE_RE.search(before):
            continue
        after_clause = re.split(r"[.!?\n;,]", text[m.end(): m.end() + 48])[0]
        if NEGATION_AFTER_RE.search(after_clause):
            continue
        sentence = _sentence_around_match(text, m.start(), m.end(), m.group(0), radius=120)
        if ACCOMMODATION_NOISE_RE.search(sentence):
            continue
        return True
    return False



_PRODUCT_NEG_BENIGN_PHRASES_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"nicht\s+nur|not\s+only|niet\s+alleen|pas\s+seulement|не\s+только|не\s+лише|не\s+тільки|"
    r"nicht\s+ohne|not\s+without|niet\s+zonder|pas\s+sans|non\s+senza|не\s+без|"
    r"(?:verpassen|vergessen)\s+sie\s+nicht|don['’]?t\s+miss|do\s+not\s+miss|mis\s+niet|ne\s+manquez\s+pas|"
    r"не\s+пропустите|не\s+пропустіть|"
    r"ohne\s+(?:gentechnik|voranmeldung|anmeldung|termin(?:vereinbarung)?|zusatzstoffe|konservierungsstoffe|"
    r"chemie|pestizide|antibiotika|zwischenhändler|zwischenhaendler|plastik|verpackung|zuckerzusatz|kühlung|"
    r"umwege|käfig(?:haltung)?|kaefig(?:haltung)?|massentierhaltung|künstliche\s+\w+|kuenstliche\s+\w+)|"
    r"without\s+(?:gmo|appointment|booking|additives|preservatives|chemicals|pesticides|antibiotics|plastic|packaging|added\s+sugar|cages?|detours?)|"
    r"zonder\s+(?:gmo|afspraak|toevoegingen|conserveermiddelen|bestrijdingsmiddelen|plastic|omwegen)|"
    r"sans\s+(?:ogm|rendez[\-\s]?vous|additifs|conservateurs|pesticides|plastique|sucre\s+ajouté|intermédiaires?)"
    r")(?![^\W\d_])",
    re.I,
)
_PRODUCT_NEG_CONTRAST_SPLIT_RE = re.compile(
    r"[.!?\n;:–—•|]|\s+-\s+|(?<![^\W\d_])(?:aber|jedoch|sondern|dafür|dafuer|hingegen|allerdings|but|however|instead|wel|maar|mais|ma|pero|ale|но|але|однако|проте)(?![^\W\d_])",
    re.I,
)
_PRODUCT_NEG_AFTER_SPLIT_RE = re.compile(
    r"[.!?\n;:,–—•|]|\s+-\s+|(?<![^\W\d_])(?:aber|jedoch|sondern|dafür|dafuer|hingegen|allerdings|but|however|instead|wel|maar|mais|ma|pero|ale|но|але|однако|проте)(?![^\W\d_])",
    re.I,
)
_PRODUCT_NEG_BEFORE_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"kein|keine|keinen|keiner|keines|keinem|nicht|"
    r"no|not|never|"
    r"geen|niet|"
    r"pas\s+de|pas\s+d['’]|aucun|aucune|plus\s+de|plus\s+d['’]|"
    r"ingen|intet|ikke|ej|ei|"
    r"nessun[oa]?|non\s+(?:vendiamo|abbiamo|offriamo|produciamo)|"
    r"ning[uú]n[oa]?|no\s+(?:vendemos|tenemos)|não\s+(?:vendemos|temos)|"
    r"brak|nie\s+(?:sprzedajemy|mamy|oferujemy)|žádn[ýáéě]|nemáme|neprodáváme|nepredávame|"
    r"нет|немає|не\s+(?:прода[её]м|продаємо|производим|виробляємо|предлагаем|пропонуємо)"
    r")(?![^\W\d_])",
    re.I,
)
# Prepositional negations ("ohne", "without", "zonder", "sans", etc.) only negate the noun immediately following them
# (with at most 1-2 determiners/food-adjectives in between), preventing marketing phrases like
# "Ohne Umwege frische Milch" or "Hühner leben ohne Käfig und legen Eier" from suppressing real products.
_PRODUCT_NEG_PREP_IMMEDIATE_RE = re.compile(
    r"(?<![^\W\d_])(?:ohne|without|zonder|sans|senza|sin|sem|bez|utan|без)"
    r"\s+(?:(?:ein|eine|einen|jegliche[nsr]?|irgendwelche[nsr]?|frische[nsr]?|rohe[nsr]?|tierische[nsr]?|echte[nsr]?|"
    r"any|added|raw|fresh|animal|dairy|de|du|des|d['’]|la|le|les|het|een|verse|rauwe|frais|fraîche|cru|свеж\w*|сыр\w*|добавления)\s+){0,2}$",
    re.I,
)
_PRODUCT_NEG_AFTER_RE = re.compile(
    r"^\s*(?:ist|sind|wird|werden|gibt\s+es|gibt['’]?s|haben\s+wir|verkaufen\s+wir|bieten\s+wir|führen\s+wir|bekommen\s+sie|is|are|zijn|er\s+is)?\s*"
    r"(?:es\s+|hier\s+|bei\s+uns\s+|derzeit\s+|aktuell\s+|momentan\s+|im\s+moment\s+|leider\s+|zurzeit\s+|zur\s+zeit\s+|noch\s+)*"
    r"(?:"
    r"nicht\s+mehr(?:\s+im\s+(?:sortiment|angebot))?|nicht\s+im\s+(?:sortiment|angebot)|"
    r"nicht\s+(?:erhältlich|erhaeltlich|zu\s+kaufen|vorrätig)|"
    r"(?:verkaufen|haben|bieten|führen)\s+wir\s+nicht(?:\s+mehr)?|"
    r"(?:kein(?:e[ns]?|s)|nicht)(?:\s+(?:mehr|da|vorrätig|auf\s+lager|im\s+(?:angebot|sortiment)))*\s*$|"
    r"not\s+(?:sold|in\s+stock|carried)|none\s+(?:left|available)|niet\s+verkrijgbaar|pas\s+disponible|"
    r"не\s+прода[её]м|не\s+продаємо|нет\s+в\s+наличии|немає\s+в\s+наявності"
    r")(?![^\W\d_])",
    re.I,
)
_NON_PRODUCT_NEG_TARGET_RE = re.compile(
    r"(?<![^\W\d_])(?:"
    r"versand|versandkosten|lieferung|porto|onlineshop|online[\-\s]?shop|webshop|"
    r"kartenzahlung|ec[\-\s]?karte|zahlung|mindestbestellwert|"
    r"voranmeldung|anmeldung|termin|ruhetag|problem|parkplatz|hunde?|haustiere?|"
    r"supermarkt|supermärkte|discounter|großhandel|zwischenhandel|zwischenhändler|zwischenhaendler|"
    r"massentierhaltung|käfig\w*|kaefig\w*|umwege?|"
    r"hofladen|caf[eé]|restaurant|gastronomie|shipping|delivery|card|booking|appointment|supermarket|wholesale"
    r")(?![^\W\d_])",
    re.I,
)


def _has_active_before_negation(seg: str) -> bool:
    """Return True if seg contains a negation that is not already bound to a non-product target (e.g. 'kein Supermarkt')."""
    for neg_m in _PRODUCT_NEG_BEFORE_RE.finditer(seg):
        tail = seg[neg_m.end():].strip()
        first_two = " ".join(tail.split()[:2])
        if first_two and _NON_PRODUCT_NEG_TARGET_RE.search(first_two):
            continue
        return True
    return False


def _product_match_is_negated(blob: str, m: re.Match[str]) -> bool:
    """Return True if this specific product mention is negated right before or right after it."""
    before_raw = blob[max(0, m.start() - 50): m.start()]
    clause = _PRODUCT_NEG_CONTRAST_SPLIT_RE.split(before_raw)[-1]
    clause = _PRODUCT_NEG_BENIGN_PHRASES_RE.sub(" ", clause)
    parts = clause.split(",")
    direct = parts[-1]
    if _PRODUCT_NEG_PREP_IMMEDIATE_RE.search(direct) or _has_active_before_negation(direct):
        return True
    # Handle negated comma lists like "keine Eier, Milch und Honig" while ignoring "Kein Versand, Eier ab Hof"
    if len(parts) >= 2:
        conj_words = {"und", "oder", "and", "or", "en", "of", "et", "ou", "и", "или", "та", "або"}
        direct_words = direct.strip().split()
        is_list_continuation = (
            len(direct_words) == 0
            or (len(direct_words) <= 2 and all(w in conj_words for w in direct_words))
            or (len(direct_words) == 2 and direct_words[-1] in conj_words)
            or (len(direct_words) == 3 and direct_words[-1] in conj_words and direct_words[0] in ("frische", "frischen", "fresh", "verse"))
        )
        if is_list_continuation:
            prev_seg = parts[-2]
            if _has_active_before_negation(prev_seg):
                return True
            if len(parts) >= 3 and len(prev_seg.strip().split()) <= 2:
                prev2_seg = parts[-3]
                if _has_active_before_negation(prev2_seg):
                    return True
    after_clause = _PRODUCT_NEG_AFTER_SPLIT_RE.split(blob[m.end(): m.end() + 65])[0]
    if NEGATION_AFTER_RE.search(after_clause) or _PRODUCT_NEG_AFTER_RE.search(after_clause):
        return True
    return False

def _find_valid_product_match(regex: re.Pattern[str], l2: str, blob: str) -> re.Match[str] | None:
    """Iterate all matches and return the first match that is neither negated nor contextual noise."""
    for m in regex.finditer(blob):
        if _product_match_is_negated(blob, m):
            continue
        if l2 in THIRD_PARTY_SENSITIVE_L2:
            sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0))
            if RESOLD_THIRD_PARTY_CONTEXT_RE.search(sentence):
                continue
        if l2 in NOISE_SENSITIVE_L2:
            if _match_in_recipe_section(blob, m.start()):
                continue
            sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=160)
            if RECIPE_OR_PRESS_NOISE_RE.search(sentence):
                continue
        if l2 == "wine":
            sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=140)
            if DISTILLATE_WINE_NOISE_RE.search(sentence):
                continue
        if l2 == "bread":
            sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=140)
            if KVASS_BREAD_NOISE_RE.search(sentence) and not BAKERY_CONFIRM_RE.search(sentence):
                continue
        if l2 == "milk":
            sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=140)
            if _MILK_STOUT_NOISE_RE.search(sentence) and not _DAIRY_CONFIRM_RE.search(sentence):
                continue
        if l2 == "spirits":
            sentence = _sentence_around_match(blob, m.start(), m.end(), m.group(0), radius=150)
            if not _DISTILLERY_CONFIRM_RE.search(sentence) and (
                _APITHERAPY_TINCTURE_RE.search(sentence) or _TASTING_SPIRITS_NOISE_RE.search(sentence)
            ):
                continue
        return m
    return None


def extract_from_text(
    text: str,
    raw_html: str = "",
    country: str = "",
    collect_product_debug: bool = False,
    debug_source_label: str = "main",
) -> dict[str, Any]:
    head_text = extract_html_head_text(raw_html)
    product_text = _ARCHIVE_LINE_RE.sub(" ", text)
    product_text = _COMPOUND_MUSHROOM_RE.sub(" pilze ", product_text)
    product_text = _CULINARY_COMPOUND_NOISE_RE.sub(" ", product_text)
    blob = " " + product_text.lower() + " "
    head_and_blob = f" {head_text.lower()}\n{blob}"

    l1_found: list[str] = []
    l2_found: list[str] = []
    product_debug: dict[str, str] = {}
    cc_upper = (country or "").upper()
    active_product_rules: list[tuple[re.Pattern[str], str, str]] = list(COMPILED_PRODUCT_RULES)
    if cc_upper:
        for countries_set, regex, l1, l2 in COMPILED_COUNTRY_PRODUCT_RULES:
            if cc_upper in countries_set:
                active_product_rules.append((regex, l1, l2))
    for regex, l1, l2 in active_product_rules:
        m_hit = _find_valid_product_match(regex, l2, blob)
        if m_hit:
            if l1 not in l1_found:
                l1_found.append(l1)
            if l2 not in l2_found:
                l2_found.append(l2)
            if collect_product_debug and l2 not in product_debug:
                ctx = _sentence_around_match(blob, m_hit.start(), m_hit.end(), m_hit.group(0), radius=70)
                ctx_clean = re.sub(r"\s+", " ", ctx).strip()[:130]
                product_debug[l2] = f"[{debug_source_label}] '{m_hit.group(0)}' -> {ctx_clean}"

    l2_found = strip_redundant_generic_products(l2_found)

    payments_found: list[str] = []
    for pay_key, regex in COMPILED_PAYMENT_RULES.items():
        if _has_affirmative_match(regex, blob):
            payments_found.append(pay_key)
    if raw_html and "mobile" not in payments_found and HTML_MOBILE_PAY_RE.search(raw_html):
        payments_found.append("mobile")
    if "card" in payments_found and "cash" not in payments_found:
        if ALSO_CARD_RE.search(text) and not CARD_ONLY_RE.search(text):
            payments_found.append("cash")

    organic = (
        _has_affirmative_match(COMPILED_ORGANIC_RE, head_and_blob, exclude_after_re=ORGANIC_EXCLUDE_AFTER_RE)
        or bool(EU_BIO_CERT_RE.search(text))
        or bool(raw_html and EU_BIO_CERT_RE.search(raw_html[:30000]))
    )
    gmo_free = _has_affirmative_match(GMO_FREE_RE, blob) or (
        bool(raw_html and HTML_GMO_FREE_RE.search(raw_html)) and not GMO_FREE_RE.search(blob)
    )
    self_service = _has_affirmative_match(COMPILED_SELF_SERVICE_RE, blob)
    pick_your_own = _has_affirmative_match(PICK_YOUR_OWN_RE, blob) or _has_affirmative_match(EXTRA_PICK_YOUR_OWN_RE, blob)
    has_agg_app = bool(AGGREGATOR_DELIVERY_RE.search(blob))
    preorder = (not has_agg_app) and bool(
        COMPILED_PREORDER_RE.search(blob)
        or PREORDER_SCHEDULE_RE.search(blob)
        or LOCAL_DELIVERY_RE.search(blob)
    )
    site_has_shop = bool(
        HAS_ONSITE_SHOP_RE.search(f"{head_text}\n{text[:15000]}")
        or SITE_SHOP_OR_CART_RE.search(f"{head_text}\n{text[:15000]}")
    )
    site_has_farm_shop = bool(
        re.search(
            r"(?<![^\W\d_])(?:hofladen|bauernladen|bauernmarkt|boerderijwinkel|hoevewinkel|landwinkel|"
            r"farm\s+shop|gårdbutik|gårdsbutik|gårdsbutikk|tilamyymälä|boutique\s+à\s+la\s+ferme|"
            r"фермерськ\w*\s+лавк\w*|фермерск\w*\s+лавк\w*)(?![^\W\d_])",
            f"{head_text}\n{text[:15000]}",
            re.I,
        )
    )
    site_is_beekeeper_only = bool(
        not site_has_farm_shop
        and "honey" in l2_found
        and re.search(
            r"(?<![^\W\d_])(?:imkerei|imker|honigautomat|bienenhaltung|bienenhof|honigverkauf|"
            r"beekeeper|beekeeping|apiary|apiculture|apicoltura|imkerij|pasieka|včelařství|včelárstvo|"
            r"пасіка|пасека|бджільництв\w*|пчеловодств\w*)(?![^\W\d_])",
            f"{head_text}\n{text[:1500]}",
            re.I,
        )
    )
    tasting = _has_affirmative_match(SITE_TASTING_RE, blob)
    tours = _has_affirmative_match(SITE_TOURS_RE, blob)
    workshops = _has_affirmative_match(SITE_WORKSHOPS_RE, blob)
    gastro_sample = f"{head_text}\n{text[:30000]}"
    cafe = _has_affirmative_match(SITE_CAFE_RE, gastro_sample)
    playground = _has_affirmative_match(SITE_PLAYGROUND_RE, gastro_sample)
    animals = _has_affirmative_match(SITE_ANIMALS_RE, gastro_sample)
    parking = _has_affirmative_match(SITE_PARKING_RE, gastro_sample)
    restaurant = _has_onsite_restaurant(gastro_sample)
    buffet = _has_onsite_buffet(gastro_sample)
    accommodation = _has_onsite_accommodation(f"{head_text}\n{text}")
    has_no_online = bool(NO_ONLINE_SHOP_RE.search(blob))
    _html_no_styles = re.sub(r"<style[^>]*>.*?</style>", " ", raw_html, flags=re.I | re.S) if raw_html else ""
    online_order = (not has_no_online) and (
        _has_affirmative_match(SITE_ONLINE_ORDER_RE, blob)
        or bool(_html_no_styles and HTML_ONLINE_SHOP_RE.search(_html_no_styles))
    )
    has_vending_machine = bool(VENDING_MACHINE_SITE_RE.search(blob))
    self_service_hours = extract_self_service_hours(text)
    is_24_7 = _has_physical_247_match(text) or (self_service_hours == "24/7")
    opening_hours = extract_hours_from_text(text, raw_html)
    verbal_hours_note = None if opening_hours else extract_verbal_hours_note(text)
    preorder_schedule = extract_preorder_schedule(text, raw_html)
    delivery_areas, delivery_fee = extract_delivery_info(text)
    order_methods = extract_order_methods(text)
    seasonal_note = extract_seasonal_note(text)
    seasonal_closed = bool(SEASON_CLOSED_RE.search(text))
    phone = extract_phone_from_text(text, raw_html)
    addresses = _collect_address_candidates(text, raw_html, country=country)
    address = addresses[0] if addresses else None
    vacation_notice = extract_vacation_notice(text)
    _dir_partner_m = PARTNER_LIST_START_RE.search(text)
    _dir_scope = text[: _dir_partner_m.start()] if _dir_partner_m else text
    dir_m = DIRECTIONS_HINT_RE.search(_dir_scope)
    directions_hint = re.sub(r"\s+", " ", dir_m.group(1)).strip(" ()") if dir_m else None

    out: dict[str, Any] = {
        "products_l1": l1_found,
        "products_l2": l2_found,
        "payments": payments_found,
        "site_payments_checked": True,
        "organic": organic,
        "gmo_free": gmo_free,
        "self_service": self_service,
        "pick_your_own": pick_your_own,
        "preorder": preorder or bool(preorder_schedule),
        "preorder_schedule": preorder_schedule,
        "delivery_areas": delivery_areas,
        "delivery_fee": delivery_fee,
        "order_methods": order_methods,
        "tasting": tasting,
        "tours": tours,
        "workshops": workshops,
        "cafe": cafe,
        "playground": playground,
        "animals": animals,
        "parking": parking,
        "restaurant": restaurant,
        "buffet": buffet,
        "accommodation": accommodation,
        "online_order": online_order,
        "site_has_shop": site_has_shop,
        "site_has_farm_shop": site_has_farm_shop,
        "site_is_beekeeper_only": site_is_beekeeper_only,
        "hospitality_caution": bool(
            not site_has_shop
            and len({m.group(0).lower() for m in SITE_HOSPITALITY_CAUTION_RE.finditer(text[:15000])}) >= 2
        ),
        "has_vending_machine": has_vending_machine,
        "is_24_7": is_24_7,
        "opening_hours": opening_hours,
        "verbal_hours_note": verbal_hours_note,
        "self_service_hours": self_service_hours,
        "seasonal_note": seasonal_note,
        "seasonal_closed": seasonal_closed,
        "phone": phone,
        "address": address,
        "vacation_notice": vacation_notice,
        "directions_hint": directions_hint,
    }
    if len(addresses) > 1:
        out["addresses"] = addresses
    if collect_product_debug and product_debug:
        out["_product_debug"] = product_debug
    return out


def _merge_extracted_dicts(primary: dict[str, Any], secondary: dict[str, Any]) -> dict[str, Any]:
    """Merge subpage findings into homepage findings without overwriting stronger homepage hours/phone/address."""
    out = dict(primary)
    l1 = list(out.get("products_l1") or [])
    for k in secondary.get("products_l1") or []:
        if k not in l1:
            l1.append(k)
    l2 = list(out.get("products_l2") or [])
    for k in secondary.get("products_l2") or []:
        if k not in l2:
            l2.append(k)
    out["products_l1"] = l1
    out["products_l2"] = strip_redundant_generic_products(l2)

    pays = list(out.get("payments") or [])
    for pk in secondary.get("payments") or []:
        if pk not in pays:
            pays.append(pk)
    out["payments"] = pays

    for flag in (
        "organic", "gmo_free", "self_service", "pick_your_own", "preorder",
        "site_has_shop", "site_has_farm_shop", "site_is_beekeeper_only", "tasting", "tours", "workshops", "cafe", "playground", "animals", "parking", "restaurant", "buffet", "accommodation", "online_order", "hospitality_caution", "has_vending_machine", "is_24_7", "seasonal_closed",
    ):
        out[flag] = bool(out.get(flag) or secondary.get(flag))

    if secondary.get("opening_hours"):
        if not out.get("opening_hours") or (
            out.get("opening_hours") == "by appointment" and secondary["opening_hours"] != "by appointment"
        ):
            out["opening_hours"] = secondary["opening_hours"]

    if secondary.get("preorder_schedule"):
        cur_ps = dict(out.get("preorder_schedule") or {})
        sec_ps = secondary["preorder_schedule"]
        if isinstance(sec_ps, dict):
            if not cur_ps:
                cur_ps = dict(sec_ps)
            else:
                if sec_ps.get("type") == "slaughter_dates":
                    cur_ps["type"] = "slaughter_dates"
                for pk, pv in sec_ps.items():
                    if pk != "type" and pv and not cur_ps.get(pk):
                        cur_ps[pk] = pv
            out["preorder_schedule"] = cur_ps
            out["preorder"] = True

    d_areas = list(out.get("delivery_areas") or [])
    for area in secondary.get("delivery_areas") or []:
        if area not in d_areas and len(d_areas) < 8:
            d_areas.append(area)
    out["delivery_areas"] = d_areas
    out["delivery_fee"] = bool(out.get("delivery_fee") or secondary.get("delivery_fee"))

    om_list = list(out.get("order_methods") or [])
    for om in secondary.get("order_methods") or []:
        if om not in om_list:
            om_list.append(om)
    out["order_methods"] = om_list
    out["site_payments_checked"] = bool(out.get("site_payments_checked") or secondary.get("site_payments_checked"))

    if not out.get("self_service_hours") and secondary.get("self_service_hours"):
        out["self_service_hours"] = secondary["self_service_hours"]
    if not out.get("seasonal_note") and secondary.get("seasonal_note"):
        out["seasonal_note"] = secondary["seasonal_note"]
    if not out.get("phone") and secondary.get("phone"):
        out["phone"] = secondary["phone"]
    if not out.get("address") and secondary.get("address"):
        out["address"] = secondary["address"]
    if not out.get("vacation_notice") and secondary.get("vacation_notice"):
        out["vacation_notice"] = secondary["vacation_notice"]
    if not out.get("directions_hint") and secondary.get("directions_hint"):
        out["directions_hint"] = secondary["directions_hint"]
    if out.get("opening_hours"):
        out["verbal_hours_note"] = None
    elif not out.get("verbal_hours_note") and secondary.get("verbal_hours_note"):
        out["verbal_hours_note"] = secondary["verbal_hours_note"]

    merged_addrs: list[dict[str, Any]] = []
    seen_fmt: set[str] = set()
    for src in (primary, secondary):
        src_list = src.get("addresses") or ([src["address"]] if src.get("address") else [])
        for a in src_list:
            if isinstance(a, dict) and a.get("formatted"):
                key = a["formatted"].lower()
                if key not in seen_fmt:
                    seen_fmt.add(key)
                    merged_addrs.append(a)
    if len(merged_addrs) > 1:
        out["addresses"] = merged_addrs[:6]
    p_dbg = dict(primary.get("_product_debug") or {})
    for dk, dv in (secondary.get("_product_debug") or {}).items():
        if dk not in p_dbg:
            p_dbg[dk] = dv
    if p_dbg:
        out["_product_debug"] = p_dbg
    return out


_DE_NUM_WORDS = {
    "ein": 1, "eine": 1, "einen": 1, "einem": 1, "einer": 1,
    "zwei": 2, "drei": 3, "vier": 4, "fünf": 5, "fuenf": 5,
    "sechs": 6, "sieben": 7, "acht": 8,
    "one": 1, "two": 2, "three": 3, "four": 4, "five": 5, "six": 6, "seven": 7,
}

_SLAUGHTER_CUE_RE = re.compile(
    r"(?:schlachttermin\w*|geschlachtet|gechlachtet|schlachten\s+je|schlachtung\b|slaughter\s+date\w*|ubój|porážk\w*|убо[йя])",
    re.I,
)
_MONTHLY_RANGE_RE = re.compile(
    r"(?P<n1>\d+|ein|zwei|drei|vier|fünf|fuenf|one|two|three|four)\s*(?:bis|[-–—]|to)\s*"
    r"(?P<n2>\d+|zwei|drei|vier|fünf|fuenf|sechs|two|three|four|five|six)\s*"
    r"(?:mal|x|schwein\w*|tier\w*|rind\w*|pigs?|cattle)?\s*(?:pro|im|per|a)\s*(?:monat|month)",
    re.I,
)
_MID_MONTH_RE = re.compile(r"(?:zur\s+mitte\s+des\s+monats|mitte\s+des\s+monats|mid[\-\s]?month)", re.I)
_POULTRY_FREQ_RE = re.compile(
    r"(?:hähnchen|hühner|geflügel|chicken|poultry|kurczak|drůbež)[^.\n]{0,80}?"
    r"(?P<cnt>\d+|ein|zwei|drei|vier|once|twice)\s*(?:x|mal)?\s*(?:jährlich|im\s+jahr|pro\s+jahr|a\s+year|per\s+year|yearly)",
    re.I,
)
_FRESH_AFTER_SALE_RE = re.compile(
    r"(?:bis\s+zu\s+|up\s+to\s+)(?P<days>\d+|ein|eine|zwei|drei|vier|fünf|fuenf|sechs|sieben|one|two|three|four|five|six|seven)\s*"
    r"(?:tag(?:e|en)?|days?)\s*(?:nach\s+(?:jeweiligem\s+)?(?:verkaufstermin|schlachttermin|abholtermin)|after\s+(?:the\s+)?(?:sale|collection|slaughter)\s+date)",
    re.I,
)
_FROZEN_ALWAYS_RE = re.compile(
    r"(?:tiefgefroren\w*[^.\n]{0,60}(?:immer|jederzeit|ständig|durchgehend)\s+verfügbar|"
    r"(?:immer|jederzeit|ständig)\s+tiefgefroren\w*[^.\n]{0,30}verfügbar|"
    r"deep[\-\s]?frozen[^.\n]{0,40}always\s+available|"
    r"frozen\s+(?:meat|products?)\s+always\s+available)",
    re.I,
)
_SCHEDULE_IMG_RE = re.compile(
    r'<img\b[^>]+(?:alt|title|src)\s*=\s*["\'][^"\']*(?:termin|schlacht|verkauf|abhol|preis|kalender|schedule|calendar)[^"\']*["\']',
    re.I,
)
_DELIVERY_AREAS_DE_RE = re.compile(
    r"(?i:(?:liefern\s+wir|lieferung)(?:\s+(?:die\s+ware|ihre\s+bestellung|euch|ihnen|gerne|auch)){0,3}"
    r"(?:\s+gegen\s+(?:einen\s+)?(?:geringen|kleinen|leichten|moderaten)?\s*aufpreis)?"
    r"\s+(?:nach|in\s+den\s+raum|in))\s+"
    r"(?P<areas>[A-ZÄÖÜ][A-Za-zÄÖÜäöüß\-]{2,32}(?:\s*(?:(?i:bzw\.?|und|oder)|,|/)\s*[A-ZÄÖÜ][A-Za-zÄÖÜäöüß\-]{2,32}){0,4})",
    re.U,
)
_DELIVERY_AREAS_EN_RE = re.compile(
    r"(?i:(?:we\s+deliver|local\s+delivery|home\s+delivery)(?:\s+(?:orders|goods|products))?(?:\s+for\s+a\s+small\s+fee)?\s+to)\s+"
    rf"(?P<areas>[{_UC}][{_AL}\-]{{2,32}}(?:\s*(?:(?i:and|or)|,|/)\s*[{_UC}][{_AL}\-]{{2,32}}){{0,4}})",
    re.U,
)
_DELIVERY_FEE_RE = re.compile(
    r"(?:gegen\s+(?:einen\s+)?(?:geringen|kleinen|leichten|moderaten)?\s*aufpreis|liefergebühr|versandkosten|"
    r"small\s+(?:delivery\s+)?fee|delivery\s+charge|surcharge|aufpreis)",
    re.I,
)
_DELIVERY_AREA_STOP = {
    "Absprache", "Vereinbarung", "Wunsch", "Bestellung", "Hause", "Haus", "Deutschland",
    "Europa", "Umkreis", "Umgebung", "Region", "Aufpreis", "Anfrage", "Voraus", "Folge",
}
_ORDER_CTX_PHONE_RE = re.compile(
    r"(?:bestell\w*[^.!\n]{0,120}(?:telefonisch|per\s+telefon|anrufen)|(?:telefonisch|per\s+telefon)\s*\(?\+?\d|"
    r"order\w*[^.!\n]{0,80}(?:by\s+phone|phone)|zamów\w*[^.!\n]{0,60}telefoniczn|заказ\w*[^.!\n]{0,60}телефон)",
    re.I,
)
_ORDER_CTX_FORM_RE = re.compile(
    r"(?:kontaktformular|bestellformular|contact\s+form|order\s+form|formulaire\s+de\s+(?:contact|commande)|formularz\s+kontaktow|контактн\w*\s+форм)",
    re.I,
)
_ORDER_CTX_EMAIL_RE = re.compile(
    r"(?:bestell\w*[^.!\n]{0,100}(?:e[\-\s]?mail|mail)|order\w*[^.!\n]{0,80}(?:e[\-\s]?mail|email)|per\s+e[\-\s]?mail\s+bestell)",
    re.I,
)
_ORDER_CTX_ONLINE_RE = re.compile(
    r"(?:online\s+bestell\w*|bestel\s+online|click\s*&\s*collect|click\s+and\s+collect|réservez\s+votre\s+colis)",
    re.I,
)


def _to_small_int(tok: str) -> int | None:
    low = tok.strip().lower()
    if low.isdigit():
        return int(low)
    if low == "once":
        return 1
    if low == "twice":
        return 2
    return _DE_NUM_WORDS.get(low)


def extract_order_methods(text: str) -> list[str]:
    methods: list[str] = []
    if _ORDER_CTX_PHONE_RE.search(text):
        methods.append("phone")
    if _ORDER_CTX_FORM_RE.search(text):
        methods.append("contact_form")
    if _ORDER_CTX_EMAIL_RE.search(text):
        methods.append("email")
    if _ORDER_CTX_ONLINE_RE.search(text):
        methods.append("online")
    return methods


def extract_delivery_info(text: str) -> tuple[list[str], bool]:
    areas: list[str] = []
    seen: set[str] = set()
    for pat in (_DELIVERY_AREAS_DE_RE, _DELIVERY_AREAS_EN_RE):
        for m in pat.finditer(text):
            raw_chunk = m.group("areas").strip(" .,;:")
            parts = re.split(r"\s*(?:bzw\.?|und|oder|and|or|,|/)\s*", raw_chunk, flags=re.I)
            for part in parts:
                clean = part.strip(" .,;:()").rstrip(".")
                if not clean or len(clean) < 3 or clean in _DELIVERY_AREA_STOP:
                    continue
                if clean.lower() not in seen:
                    seen.add(clean.lower())
                    areas.append(clean)
            if len(areas) >= 8:
                break
    has_fee = bool((areas or LOCAL_DELIVERY_RE.search(text)) and _DELIVERY_FEE_RE.search(text))
    return areas[:8], has_fee


def extract_preorder_schedule(text: str, raw_html: str = "") -> dict[str, Any] | None:
    """Extract structured slaughter/pre-order schedule details without relying on hardcoded farm names."""
    has_preorder_cue = bool(PREORDER_SCHEDULE_RE.search(text))
    has_slaughter = bool(_SLAUGHTER_CUE_RE.search(text))
    if not (has_preorder_cue or has_slaughter):
        return None

    sched: dict[str, Any] = {
        "type": "slaughter_dates" if has_slaughter else "preorder_dates",
    }

    mm = _MONTHLY_RANGE_RE.search(text)
    if mm:
        n1 = _to_small_int(mm.group("n1"))
        n2 = _to_small_int(mm.group("n2"))
        if n1 and n2 and n1 <= n2 <= 20:
            sched["freq_monthly"] = f"{n1}-{n2}"
    if _MID_MONTH_RE.search(text):
        sched["mid_month"] = True

    pm = _POULTRY_FREQ_RE.search(text)
    if pm:
        cnt = _to_small_int(pm.group("cnt"))
        if cnt and 1 <= cnt <= 12:
            sched["poultry_per_year"] = cnt

    fm = _FRESH_AFTER_SALE_RE.search(text)
    if fm:
        days = _to_small_int(fm.group("days"))
        if days and 1 <= days <= 14:
            sched["fresh_after_days"] = days

    if _FROZEN_ALWAYS_RE.search(text):
        sched["frozen_available"] = True

    if raw_html and _SCHEDULE_IMG_RE.search(raw_html):
        sched["schedule_on_site_image"] = True

    return sched


def _looks_like_html_bytes(raw_bytes: bytes) -> bool:
    head = raw_bytes[:512].lstrip().lower()
    return any(marker in head for marker in (b"<!doctype", b"<html", b"<head", b"<body", b"<meta"))


_SHARED_SSL_CTX: ssl.SSLContext | None = None
_SSL_CTX_LOCK = threading.Lock()
_THREAD_LOCAL = threading.local()


def _get_shared_ssl_context() -> ssl.SSLContext:
    global _SHARED_SSL_CTX
    if _SHARED_SSL_CTX is None:
        with _SSL_CTX_LOCK:
            if _SHARED_SSL_CTX is None:
                _SHARED_SSL_CTX = ssl.create_default_context()
    return _SHARED_SSL_CTX


def _create_connection_ipv4_first(
    address: tuple[str, int],
    timeout: Any = socket._GLOBAL_DEFAULT_TIMEOUT,
    source_address: tuple[str, int] | None = None,
) -> socket.socket:
    """Connect trying IPv4 (AF_INET) addresses before IPv6 (AF_INET6) to avoid hanging/unreachable IPv6 routes on CI runners."""
    host, port = address
    infos = socket.getaddrinfo(host, port, 0, socket.SOCK_STREAM)
    infos.sort(key=lambda item: 0 if item[0] == socket.AF_INET else 1)
    for _, _, _, _, sa in infos:
        ip_str = str(sa[0]).split("%", 1)[0]
        if not is_public_ip(ip_str):
            raise SSRFBlockedError(f"Заблокирован приватный/внутренний IP при подключении: {ip_str}")
    last_err: OSError | None = None
    for af, socktype, proto, _, sa in infos:
        sock: socket.socket | None = None
        try:
            sock = socket.socket(af, socktype, proto)
            if timeout is not socket._GLOBAL_DEFAULT_TIMEOUT:
                sock.settimeout(timeout)
            if source_address:
                sock.bind(source_address)
            sock.connect(sa)
            return sock
        except OSError as exc:
            last_err = exc
            if sock is not None:
                sock.close()
    if last_err is not None:
        raise last_err
    raise OSError("getaddrinfo returns an empty list")


class _IPv4FirstHTTPConnection(http.client.HTTPConnection):
    def connect(self) -> None:
        self.sock = _create_connection_ipv4_first((self.host, self.port), self.timeout, self.source_address)
        if self._tunnel_host:
            self._tunnel()


class _IPv4FirstHTTPSConnection(http.client.HTTPSConnection):
    def connect(self) -> None:
        sock = _create_connection_ipv4_first((self.host, self.port), self.timeout, self.source_address)
        if self._tunnel_host:
            self.sock = sock
            self._tunnel()
            server_hostname = self._tunnel_host
        else:
            server_hostname = self.host
        self.sock = self._context.wrap_socket(sock, server_hostname=server_hostname)


class _IPv4FirstHTTPHandler(urllib.request.HTTPHandler):
    def http_open(self, req):
        return self.do_open(_IPv4FirstHTTPConnection, req)


class _IPv4FirstHTTPSHandler(urllib.request.HTTPSHandler):
    def https_open(self, req):
        return self.do_open(_IPv4FirstHTTPSConnection, req, context=self._context)


def _get_thread_opener() -> urllib.request.OpenerDirector:
    opener = getattr(_THREAD_LOCAL, "opener", None)
    if opener is None:
        opener = urllib.request.build_opener(
            _IPv4FirstHTTPHandler(),
            _IPv4FirstHTTPSHandler(context=_get_shared_ssl_context()),
            SafeRedirectHandler(),
        )
        _THREAD_LOCAL.opener = opener
    return opener


def _read_response_bytes(resp: Any, max_bytes: int = MAX_HTML_BYTES) -> tuple[bytes, bool]:
    """Read HTTP body with gzip/deflate decompression and strict memory cap against zip bombs."""
    enc = (resp.headers.get("Content-Encoding") or "").lower().strip()
    raw = resp.read(max_bytes + 1)
    truncated = len(raw) > max_bytes
    if truncated:
        raw = raw[:max_bytes]
    if enc == "gzip":
        try:
            decomp = zlib.decompressobj(16 + zlib.MAX_WBITS)
            out = decomp.decompress(raw, max_bytes)
            return out, truncated or bool(decomp.unconsumed_tail)
        except Exception:
            return raw, truncated
    if enc == "deflate":
        for wbits in (zlib.MAX_WBITS, -zlib.MAX_WBITS):
            try:
                decomp = zlib.decompressobj(wbits)
                out = decomp.decompress(raw, max_bytes)
                return out, truncated or bool(decomp.unconsumed_tail)
            except Exception:
                continue
    return raw, truncated


def _make_headers(country: str = "", browser_ua: bool = False) -> dict[str, str]:
    accept_lang = COUNTRY_ACCEPT_LANG.get((country or "").upper(), "de,nl,en;q=0.8")
    if browser_ua:
        return {
            "User-Agent": BROWSER_USER_AGENT,
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
            "Accept-Language": accept_lang,
            "Accept-Encoding": "gzip, deflate",
            "Upgrade-Insecure-Requests": "1",
            "Sec-Fetch-Dest": "document",
            "Sec-Fetch-Mode": "navigate",
            "Sec-Fetch-Site": "none",
        }
    return {
        "User-Agent": USER_AGENT,
        "Accept": "text/html,application/xhtml+xml;q=0.9,*/*;q=0.8",
        "Accept-Language": accept_lang,
        "Accept-Encoding": "gzip, deflate",
    }


def fetch_and_analyze(
    url: str,
    timeout_sec: int = DEFAULT_TIMEOUT_SEC,
    country: str = "",
    _use_browser_ua: bool = False,
    include_diag_snippet: bool = False,
) -> dict[str, Any]:
    if is_parked_domain(url):
        return {
            "status": "parked",
            "error": f"Парковочный домен или каталог: {url}",
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    if is_directory_domain(url):
        return {
            "status": "directory",
            "error": f"Сайт ассоциации / каталога точек: {url}",
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    try:
        validate_public_url(url, resolve_dns=True)
    except SSRFBlockedError as exc:
        return {
            "status": "blocked_ssrf",
            "error": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    except socket.gaierror as exc:
        # Fast fail without sleeping or flushing shared DNS cache; HIDE_LINK_FAIL_THRESHOLD handles retries safely
        return {
            "status": "dead",
            "error": str(exc),
            "confirmed_fail": False,
            "checked_at": utc_now_iso(),
            "extracted": {},
        }

    opener = _get_thread_opener()
    headers = _make_headers(country, browser_ua=_use_browser_ua)
    req = urllib.request.Request(_encode_url_for_http(url), headers=headers, method="GET")
    t_start = time.monotonic()
    try:
        with opener.open(req, timeout=timeout_sec) as resp:
            ctype = (resp.headers.get("Content-Type") or "").lower()
            if ctype and "text/html" not in ctype and "application/xhtml" not in ctype:
                return {
                    "status": "ok",
                    "http_code": resp.status,
                    "checked_at": utc_now_iso(),
                    "extract_version": EXTRACT_VERSION,
                    "extracted": {},
                }
            raw_bytes, truncated = _read_response_bytes(resp, MAX_HTML_BYTES)
            if not ctype and not _looks_like_html_bytes(raw_bytes):
                return {
                    "status": "ok",
                    "http_code": resp.status,
                    "checked_at": utc_now_iso(),
                    "extract_version": EXTRACT_VERSION,
                    "extracted": {},
                }

            charset = resp.headers.get_content_charset() or "utf-8"
            try:
                raw_html = raw_bytes.decode(charset, errors="replace")
            except LookupError:
                raw_html = raw_bytes.decode("utf-8", errors="replace")

            final_url = resp.geturl() or url
            if is_parked_domain(final_url):
                return {
                    "status": "parked",
                    "redirect_to": final_url,
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }
            if is_directory_domain(final_url):
                return {
                    "status": "directory",
                    "redirect_to": final_url,
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }

            text = html_to_clean_text(raw_html)
            if is_gambling_hijack(text, raw_html):
                return {
                    "status": "parked",
                    "reason": "gambling_hijack",
                    "error": "Домен перехвачен под казино / гэмблинг",
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }
            if is_offtopic_mismatch(text, raw_html):
                return {
                    "status": "parked",
                    "reason": "offtopic_mismatch",
                    "error": "Профиль сайта не совпадает с фермерской/пищевой продукцией",
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }
            if is_soft_404(text, raw_html):
                return {
                    "status": "dead",
                    "reason": "soft_404",
                    "confirmed_fail": True,
                    "error": "Обнаружена страница 404 (Soft-404 при HTTP 200)",
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }
            if (len(text) < 4000 and UNDER_CONSTRUCTION_CONTENT_RE.search(text)) or UNDER_CONSTRUCTION_HTML_RE.search(raw_html[:15000]):
                return {
                    "status": "under_construction",
                    "reason": "under_construction",
                    "error": "Сайт находится в разработке / скоро открытие",
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }
            if (len(text) < 4000 and PARKED_CONTENT_RE.search(text)) or PARKED_HTML_RE.search(raw_html[:15000]):
                is_recent_reg = bool(RECENTLY_REGISTERED_RE.search(text) or RECENTLY_REGISTERED_RE.search(raw_html[:15000]))
                return {
                    "status": "parked",
                    "reason": "recently_registered" if is_recent_reg else "placeholder_or_unconnected",
                    "error": (
                        "Домен недавно зарегистрирован (заглушка регистратора)"
                        if is_recent_reg
                        else "Обнаружена парковочная страница или непривязанный домен"
                    ),
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }
            if is_directory_page(final_url, text, raw_html):
                return {
                    "status": "directory",
                    "error": "Обнаружен каталог / карта ассоциации производителей",
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }

            # Follow <frameset><frame src="..."></frameset> domain forwarding (common on older German farm domains)
            if re.search(r"<frameset\b", raw_html[:15000], re.I):
                fm = re.search(r'<frame\b[^>]*\bsrc\s*=\s*["\']([^"\']+)["\']', raw_html[:15000], re.I)
                if fm:
                    frame_url = urllib.parse.urljoin(final_url, html_lib.unescape(fm.group(1)).strip())
                    if frame_url.rstrip("/") != final_url.rstrip("/") and not should_skip_url(frame_url):
                        return fetch_and_analyze(
                            frame_url,
                            timeout_sec=timeout_sec,
                            country=country,
                            _use_browser_ua=_use_browser_ua,
                            include_diag_snippet=include_diag_snippet,
                        )

            extracted = extract_from_text(text, raw_html, country=country, collect_product_debug=include_diag_snippet, debug_source_label="main")
            if (
                not _use_browser_ua
                and len(text) < 250
                and not extracted.get("products_l2")
                and not extracted.get("opening_hours")
                and not extracted.get("phone")
                and not extracted.get("address")
            ):
                return fetch_and_analyze(
                    url,
                    timeout_sec=timeout_sec,
                    country=country,
                    _use_browser_ua=True,
                    include_diag_snippet=include_diag_snippet,
                )
            combined_text = text
            combined_html = raw_html
            main_elapsed = time.monotonic() - t_start

            # Smart subpage budget: follow product/menu/hours/contact subpages when data is missing or homepage has <3 products
            subpages_used: list[str] = []
            subpages_diag: list[str] = []
            has_gastro_nav = bool(GASTRO_NAV_LINK_RE.search(raw_html[:150000]))
            has_accom_nav = bool(ACCOMMODATION_NAV_LINK_RE.search(raw_html))
            need_products = len(extracted.get("products_l2") or []) < 3
            need_gastro = has_gastro_nav and (not extracted.get("buffet") or not extracted.get("restaurant") or not extracted.get("cafe") or not extracted.get("playground"))
            need_accommodation = has_accom_nav and not extracted.get("accommodation")
            has_concrete_hours = bool(
                extracted.get("opening_hours")
                and str(extracted.get("opening_hours")).strip().lower() != "by appointment"
            )
            need_subpage = (
                need_products
                or need_gastro
                or need_accommodation
                or not has_concrete_hours
                or not extracted.get("address")
                or not extracted.get("phone")
                or (extracted.get("preorder") and not extracted.get("preorder_schedule"))
            )
            subpages_skipped_slow = bool(need_subpage and main_elapsed > SLOW_HOST_THRESHOLD_SEC)
            if need_subpage and not subpages_skipped_slow:
                sub_urls = find_contact_subpage_urls(
                    final_url,
                    raw_html,
                    max_urls=MAX_SUBPAGES,
                    need_products=need_products,
                    need_gastro=need_gastro,
                    need_accommodation=need_accommodation,
                    need_address=not extracted.get("address"),
                    need_hours=not has_concrete_hours,
                )
                sub_timeout = min(timeout_sec, SUBPAGE_TIMEOUT_SEC)
                url_budget_sec = max(timeout_sec * 2.0, 14.0)
                for idx, sub_url in enumerate(sub_urls):
                    has_remaining_gastro = need_gastro and (not extracted.get("buffet")) and any(
                        GASTRO_NAV_LINK_RE.search(u) for u in sub_urls[idx:]
                    )
                    has_remaining_accom = need_accommodation and (not extracted.get("accommodation")) and any(
                        ACCOMMODATION_NAV_LINK_RE.search(u) for u in sub_urls[idx:]
                    )
                    still_want_product_subpage = (len(extracted.get("products_l2") or []) < 3) and idx == 0
                    has_concrete_hours_now = bool(
                        extracted.get("opening_hours")
                        and str(extracted.get("opening_hours")).strip().lower() != "by appointment"
                    )
                    if (
                        extracted.get("products_l2")
                        and has_concrete_hours_now
                        and extracted.get("address")
                        and not has_remaining_gastro
                        and not has_remaining_accom
                        and not still_want_product_subpage
                    ):
                        if idx >= 1 or extracted.get("phone"):
                            break
                    if (time.monotonic() - t_start) >= url_budget_sec:
                        break
                    try:
                        validate_public_url(sub_url, resolve_dns=True)
                        sub_req = urllib.request.Request(_encode_url_for_http(sub_url), headers=headers, method="GET")
                        with opener.open(sub_req, timeout=sub_timeout) as sresp:
                            sctype = (sresp.headers.get("Content-Type") or "").lower()
                            if not sctype or "text/html" in sctype or "application/xhtml" in sctype:
                                sbytes, _ = _read_response_bytes(sresp, MAX_HTML_BYTES)
                                if sctype or _looks_like_html_bytes(sbytes):
                                    scharset = sresp.headers.get_content_charset() or "utf-8"
                                    try:
                                        shtml = sbytes.decode(scharset, errors="replace")
                                    except LookupError:
                                        shtml = sbytes.decode("utf-8", errors="replace")
                                    stext = html_to_clean_text(shtml)
                                    is_s404 = is_soft_404(stext, shtml)
                                    if include_diag_snippet:
                                        s_snip = re.sub(r"\s+", " ", stext).strip()[:200]
                                        s_flag = " [soft-404]" if is_s404 else ""
                                        subpages_diag.append(
                                            f"{sub_url} | HTTP={sresp.status}{s_flag} | len={len(stext)} | {s_snip}"
                                        )
                                    if is_s404:
                                        continue
                                    sub_ext = extract_from_text(stext, shtml, country=country, collect_product_debug=include_diag_snippet, debug_source_label=urllib.parse.urlparse(sub_url).path or "sub")
                                    extracted = _merge_extracted_dicts(extracted, sub_ext)
                                    combined_text += "\n" + stext[:10000]
                                    combined_html += "\n" + shtml[:10000]
                                    subpages_used.append(sub_url)
                            elif include_diag_snippet:
                                subpages_diag.append(f"{sub_url} | HTTP={sresp.status} | non-html ({sctype})")
                    except Exception as sub_exc:
                        if include_diag_snippet:
                            subpages_diag.append(f"{sub_url} | ERR={sub_exc}")

            # Re-check non-direct classification AFTER checking subpages (so e.g. /pages/butik saves Nordisk Brænderi!)
            non_direct_reason = detect_non_direct_site(combined_text, combined_html, extracted=extracted)
            if non_direct_reason:
                return {
                    "status": "non_direct",
                    "reason": non_direct_reason,
                    "error": f"Не прямые продажи на месте ({non_direct_reason})",
                    "checked_at": utc_now_iso(),
                    "extract_version": EXTRACT_VERSION,
                    "extracted": {},
                }

            result: dict[str, Any] = {
                "status": "ok",
                "http_code": resp.status,
                "checked_at": utc_now_iso(),
                "extract_version": EXTRACT_VERSION,
                "extracted": extracted,
            }
            if subpages_used:
                result["subpage"] = subpages_used[0]
                if len(subpages_used) > 1:
                    result["subpages"] = subpages_used
            if subpages_skipped_slow:
                result["subpages_skipped_slow"] = True
            if truncated:
                result["truncated"] = True
            if _use_browser_ua:
                result["browser_ua_fallback"] = True
            if include_diag_snippet:
                snip = re.sub(r"\s+", " ", text).strip()[:320]
                result["_diag_snippet"] = f"len={len(text)} | {snip}"
                if subpages_diag:
                    result["_diag_subpages"] = subpages_diag
                if extracted.get("_product_debug"):
                    result["_diag_product_debug"] = extracted.pop("_product_debug")
            return result
    except ParkedDomainError as exc:
        return {
            "status": "parked",
            "redirect_to": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    except DirectoryDomainError as exc:
        return {
            "status": "directory",
            "redirect_to": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    except SkipDomainRedirectError as exc:
        return {
            "status": "social_redirect",
            "redirect_to": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    except SSRFBlockedError as exc:
        return {
            "status": "blocked_ssrf",
            "error": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    except ssl.SSLError as exc:
        return {
            "status": "ssl_error",
            "error": str(exc),
            "confirmed_fail": True,
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    except urllib.error.HTTPError as exc:
        if not _use_browser_ua and exc.code in (403, 406):
            return fetch_and_analyze(url, timeout_sec=timeout_sec, country=country, _use_browser_ua=True, include_diag_snippet=include_diag_snippet)
        if exc.code in (525, 526):
            return {
                "status": "ssl_error",
                "http_code": exc.code,
                "confirmed_fail": True,
                "error": str(exc),
                "checked_at": utc_now_iso(),
                "extracted": {},
            }
        status = "dead" if exc.code in (404, 410, 521, 523, 530) else "error"
        return {
            "status": status,
            "http_code": exc.code,
            "error": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    except (urllib.error.URLError, socket.gaierror) as exc:
        reason_obj = getattr(exc, "reason", None)
        if isinstance(reason_obj, ssl.SSLError):
            return {
                "status": "ssl_error",
                "error": str(exc),
                "confirmed_fail": True,
                "checked_at": utc_now_iso(),
                "extracted": {},
            }
        reason_str = str(exc).lower()
        if not _use_browser_ua and ("timed out" in reason_str or isinstance(reason_obj, (TimeoutError, socket.timeout))):
            return fetch_and_analyze(url, timeout_sec=timeout_sec, country=country, _use_browser_ua=True, include_diag_snippet=include_diag_snippet)
        is_conn_refused = isinstance(reason_obj, ConnectionRefusedError) or "connection refused" in reason_str
        is_dead_net = (
            is_conn_refused
            or "name or service not known" in reason_str
            or "nodename nor servname" in reason_str
            or "getaddrinfo failed" in reason_str
            or "no route to host" in reason_str
            or "host is down" in reason_str
        )
        out_err: dict[str, Any] = {
            "status": "dead" if is_dead_net else "error",
            "error": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
        if is_conn_refused:
            out_err["reason"] = "connection_refused"
        return out_err
    except Exception as exc:
        if not _use_browser_ua and (isinstance(exc, (TimeoutError, socket.timeout)) or "timed out" in str(exc).lower()):
            return fetch_and_analyze(url, timeout_sec=timeout_sec, country=country, _use_browser_ua=True, include_diag_snippet=include_diag_snippet)
        return {
            "status": "error",
            "error": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }


def _select_best_site_address_for_point(p: dict[str, Any], ext: dict[str, Any]) -> dict[str, Any] | None:
    """When a website lists multiple locations (e.g. Crifo Wine Stores), match the one corresponding to this point."""
    addrs = ext.get("addresses")
    if isinstance(addrs, list) and len(addrs) > 1:
        p_addr = p.get("address") or {}
        p_pc = _normalize_postcode(str(p_addr.get("postcode") or ""))
        p_city = str(p_addr.get("city") or p.get("city") or "").strip().lower()
        p_street = str(p_addr.get("street") or "").strip().lower()
        best: dict[str, Any] | None = None
        best_score = -1
        for cand in addrs:
            if not isinstance(cand, dict) or not cand.get("formatted"):
                continue
            sc = 0
            c_pc = _normalize_postcode(str(cand.get("postcode") or ""))
            c_city = str(cand.get("city") or "").strip().lower()
            c_street = str(cand.get("street") or "").strip().lower()
            if p_pc and c_pc and p_pc == c_pc:
                sc += 50
            if p_city and c_city and (p_city in c_city or c_city in p_city):
                sc += 40
            if p_street and c_street and (p_street in c_street or c_street in p_street):
                sc += 30
            if sc > best_score:
                best_score = sc
                best = cand
        if best is not None and best_score > 0:
            return best
    addr = ext.get("address")
    return addr if isinstance(addr, dict) and addr.get("formatted") else None


def _is_bare_postcode_or_city(addr: dict[str, Any]) -> bool:
    fmt = str(addr.get("formatted") or "").strip()
    if not fmt:
        return True
    if re.fullmatch(r"\d{4,6}", fmt):
        return True
    if not addr.get("street") and (not addr.get("postcode") or not addr.get("city")):
        return True
    return False


def is_osm_point_stale(p: dict[str, Any], ref_now: datetime | None = None) -> bool:
    """Return True if the point is non-manual and its last OSM edit is older than OSM_STALE_DAYS (365d)."""
    if str(p.get("source") or "").startswith("manual"):
        return False
    ts_str = str(p.get("osm_timestamp") or "").strip()
    if not ts_str:
        return False
    try:
        dt = datetime.fromisoformat(ts_str.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        else:
            dt = dt.astimezone(timezone.utc)
        now = ref_now or utc_now()
        return (now - dt) > timedelta(days=OSM_STALE_DAYS)
    except Exception:
        return False


def _site_address_is_complete_and_plausible(cur_addr: dict[str, Any], site_addr: dict[str, Any]) -> bool:
    """Ensure a website address has street+number, postcode and city, and stays in the same postal zone/city if OSM had one."""
    s_street = str(site_addr.get("street") or "").strip()
    s_pc = _normalize_postcode(str(site_addr.get("postcode") or ""))
    s_city = str(site_addr.get("city") or "").strip()
    if not (s_street and s_pc and s_city):
        return False
    if not re.search(r"(?:\d|s\.?n\.?c\.?)", s_street, re.I):
        return False

    cur_pc = _normalize_postcode(str(cur_addr.get("postcode") or ""))
    cur_city = str(cur_addr.get("city") or "").strip().lower()
    if cur_pc:
        c_digs = re.sub(r"\D", "", cur_pc)
        s_digs = re.sub(r"\D", "", s_pc)
        same_zone = bool(len(c_digs) >= 2 and len(s_digs) >= 2 and c_digs[:2] == s_digs[:2])
        same_city = bool(cur_city and s_city and (cur_city in s_city.lower() or s_city.lower() in cur_city))
        if not (same_zone or same_city):
            return False
    return True


def apply_enrichment_to_point(
    p: dict[str, Any],
    ext: dict[str, Any],
    replace_site_data: bool = True,
    ref_now: datetime | None = None,
) -> tuple[bool, int]:
    """
    Merge website-extracted data into a point while preserving OSM provenance.
    Source priority rule:
      - If OSM object was last edited > 1 year ago (non-manual), the website is primary
        whenever it has sufficient data for a field; sparse/missing website fields are
        supplemented from OSM (with reversible backups in case the site later disappears).
      - If OSM object was edited <= 1 year ago (or is manual), OSM stays primary and the
        website only supplements missing data.
    Returns (changed, newly_added_site_products_count).
    """
    orig_point_snapshot = json.dumps(p, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    changed = False
    newly_added = 0
    osm_stale = is_osm_point_stale(p, ref_now=ref_now)

    # 1. Products: if OSM > 1 year old & website has a rich catalog (>=3 items), website leads;
    # otherwise supplement website items with OSM confirmed/inferred products.
    old_l1 = list(p.get("products_l1") or [])
    old_l1_from_site = list(p.get("products_l1_from_site") or [])
    old_l2 = list(p.get("products_l2") or [])
    old_from_site = list(p.get("products_from_site") or [])

    prod_backup = p.get("products_osm_backup")
    if isinstance(prod_backup, dict):
        orig_confirmed = list(prod_backup.get("confirmed") or [])
        orig_inferred = list(prod_backup.get("inferred") or [])
        orig_l1 = list(prod_backup.get("l1") or [])
    else:
        orig_confirmed = list(p.get("products_confirmed") or [])
        orig_inferred = list(p.get("products_inferred") or [])
        old_l1_site_set_init = set(old_l1_from_site)
        orig_l1 = [k for k in old_l1 if k not in old_l1_site_set_init]

    confirmed_set = set(orig_confirmed)
    has_split_osm = ("products_confirmed" in p) or ("products_inferred" in p) or isinstance(prod_backup, dict)

    ext_l1 = list(ext.get("products_l1") or [])
    ext_l2 = list(ext.get("products_l2") or [])

    # Pure alcohol producers (winery/distillery/brewery without farm_shop) should not pick up
    # food-pairing meat/game/poultry/fish or flavor/tasting-note fruit/apple/berry tags from drink descriptions.
    p_cats = set(p.get("categories") or [])
    p_craft = str(p.get("craft") or "").lower()
    is_pure_alcohol_producer = "farm_shop" not in p_cats and (
        p_craft in ("winery", "distillery", "brewery")
        or (
            "producer" in p_cats
            and not p_craft
            and bool({"beer", "wine", "spirits"} & (confirmed_set | set(old_l2)))
            and not bool({"beef", "pork", "poultry", "vegetables", "fruit", "apples", "cheese", "milk", "eggs", "honey"} & confirmed_set)
        )
    )
    if is_pure_alcohol_producer:
        pairing_and_notes_noise = {
            "poultry", "game", "beef", "pork", "fish", "meat_general",
            "fruit", "apples", "berries", "strawberries", "herbs",
            "milk", "raw_milk", "dairy_general", "cheese", "butter", "yogurt",
            "honey",
        }
        ext_l2 = [k for k in ext_l2 if k not in pairing_and_notes_noise]
        if p_craft == "distillery" and "wine" in ext_l2 and "spirits" in (confirmed_set | set(ext_l2)):
            ext_l2 = [k for k in ext_l2 if k != "wine"]
        if not any(k in ext_l2 for k in ("beef", "pork", "poultry", "game", "sausages", "bbq_meat", "meat_general", "fish")):
            ext_l1 = [k for k in ext_l1 if k != "meat"]
        if not any(k in ext_l2 for k in ("potatoes", "asparagus", "strawberries", "berries", "apples", "vegetables", "herbs", "mushrooms", "fruit")):
            ext_l1 = [k for k in ext_l1 if k != "produce"]
        if not any(k in ext_l2 for k in ("raw_milk", "milk", "cheese", "butter", "yogurt", "eggs", "ice_cream", "dairy_general")):
            ext_l1 = [k for k in ext_l1 if k != "dairy_eggs"]
        if not any(k in ext_l2 for k in ("honey", "jam", "oil", "pasta", "preserves")):
            ext_l1 = [k for k in ext_l1 if k != "honey_pantry"]

    # Pure beekeepers (craft=beekeeper or Imkerei/Пасека/Apiculture without farm_shop & without other OSM products)
    # should not pick up dairy/vegetable/meat/fruit noise from honey serving suggestions ("im Joghurt/Quark")
    # or bee pollination/blooming-calendar pages ("Bestäubung von Obst und Gemüse").
    p_name_low = str(p.get("name") or "").lower()
    has_beekeeper_name = bool(re.search(
        r"(?<![^\W\d_])(?:imkerei|imker|bienenhof|honighaus|honigmanufaktur|honigautomat|beekeeper|apiary|apiculture|apicoltura|imkerij|pasieka|včelařství|včelárstvo|пасіка|пасека|бджільництв\w*)(?![^\W\d_])",
        p_name_low,
        re.I,
    ))
    site_host_low = _to_idna_host(urllib.parse.urlparse(str((p.get("contacts") or {}).get("website") or "")).hostname or "").removeprefix("www.")
    has_beekeeper_domain = bool(
        site_host_low
        and re.search(
            r"(?:honig|imker|biene|honey|honing|miel|miele|pasieka|vcelar|apicult|medus|hunaja|pcela|pasika|paseka)",
            site_host_low,
            re.I,
        )
        and not re.search(
            r"(?:hofladen|bauern|obst|gemuese|milch|eier|fleisch|kaese|kartoffel|spargel|erdbeer|beeren|wein|bier|farm|boerderij|ferme)",
            site_host_low,
            re.I,
        )
    )
    non_honey_osm_prods = {k for k in (confirmed_set | set(orig_inferred)) if k not in ("honey", "jam", "preserves")}
    is_pure_beekeeper = (
        not non_honey_osm_prods
        and not ext.get("site_has_farm_shop")
        and (
            (p_craft == "beekeeper" and "farm_shop" not in p_cats)
            or (has_beekeeper_name and "farm_shop" not in p_cats)
            or (has_beekeeper_name and confirmed_set == {"honey"})
            or (has_beekeeper_domain and "farm_shop" not in p_cats)
            or (has_beekeeper_domain and confirmed_set == {"honey"})
            or (bool(ext.get("site_is_beekeeper_only")) and "farm_shop" not in p_cats)
        )
    )
    if is_pure_beekeeper:
        beekeeper_noise = {
            "yogurt", "milk", "raw_milk", "cheese", "butter", "dairy_general", "ice_cream",
            "vegetables", "potatoes", "asparagus", "mushrooms",
            "beef", "pork", "poultry", "game", "sausages", "bbq_meat", "meat_general", "fish",
            "apples", "fruit", "berries", "strawberries",
            "bread", "flour", "pasta",
        }
        ext_l2 = [k for k in ext_l2 if k not in beekeeper_noise]
        if not any(k in ext_l2 for k in ("raw_milk", "milk", "cheese", "butter", "yogurt", "eggs", "ice_cream", "dairy_general")):
            ext_l1 = [k for k in ext_l1 if k != "dairy_eggs"]
        if not any(k in ext_l2 for k in ("potatoes", "asparagus", "strawberries", "berries", "apples", "vegetables", "herbs", "mushrooms", "fruit")):
            ext_l1 = [k for k in ext_l1 if k != "produce"]
        if not any(k in ext_l2 for k in ("beef", "pork", "poultry", "game", "sausages", "bbq_meat", "meat_general", "fish")):
            ext_l1 = [k for k in ext_l1 if k != "meat"]
        if not any(k in ext_l2 for k in ("bread", "pastry", "flour")):
            ext_l1 = [k for k in ext_l1 if k != "bakery"]

    site_leads_products = bool(replace_site_data and osm_stale and len(ext_l2) >= SITE_PRIMARY_MIN_PRODUCTS)

    if site_leads_products:
        if (orig_confirmed or orig_inferred or orig_l1) and not isinstance(prod_backup, dict):
            p["products_osm_backup"] = {
                "confirmed": orig_confirmed,
                "inferred": orig_inferred,
                "l1": orig_l1,
            }
            changed = True
        new_l1 = list(dict.fromkeys(ext_l1))
        new_l1_from_site = list(new_l1)
        new_l2 = strip_redundant_generic_products(list(dict.fromkeys(ext_l2)))
        new_from_site = list(new_l2)
        for k in new_l2:
            if k not in old_l2:
                newly_added += 1
        if p.get("products_confirmed") != []:
            p["products_confirmed"] = []
            changed = True
        if p.get("products_inferred") != []:
            p["products_inferred"] = []
            changed = True
    else:
        if isinstance(prod_backup, dict):
            if p.get("products_confirmed") != orig_confirmed:
                p["products_confirmed"] = orig_confirmed
                changed = True
            if p.get("products_inferred") != orig_inferred:
                p["products_inferred"] = orig_inferred
                changed = True
            p.pop("products_osm_backup", None)
            changed = True

        if replace_site_data:
            base_l1 = list(orig_l1)
            new_l1 = list(base_l1)
            new_l1_from_site = []
            for k in ext_l1:
                if k not in new_l1:
                    new_l1.append(k)
                    new_l1_from_site.append(k)

            if has_split_osm:
                base_l2: list[str] = []
                for k in orig_confirmed + orig_inferred:
                    if k not in base_l2:
                        base_l2.append(k)
            else:
                old_site_set = set(old_from_site)
                base_l2 = [k for k in old_l2 if k not in old_site_set]

            new_l2 = list(base_l2)
            new_from_site = []
            for k in ext_l2:
                if k not in confirmed_set and k not in new_from_site:
                    new_from_site.append(k)
                if k not in new_l2:
                    new_l2.append(k)
                    if k not in old_l2:
                        newly_added += 1
        else:
            new_l1 = list(old_l1)
            new_l1_from_site = list(old_l1_from_site)
            for k in ext_l1:
                if k not in new_l1:
                    new_l1.append(k)
                    if k not in new_l1_from_site:
                        new_l1_from_site.append(k)
            new_l2 = list(old_l2)
            new_from_site = list(old_from_site)
            for k in ext_l2:
                if k not in confirmed_set and k not in new_from_site:
                    new_from_site.append(k)
                if k not in new_l2:
                    new_l2.append(k)
                    newly_added += 1

    new_l2 = strip_redundant_generic_products(new_l2)
    new_l2_set = set(new_l2)
    new_from_site = [k for k in new_from_site if k in new_l2_set]

    if new_l1 != old_l1:
        p["products_l1"] = new_l1
        changed = True
    if new_l1_from_site != old_l1_from_site:
        if new_l1_from_site:
            p["products_l1_from_site"] = new_l1_from_site
        else:
            p.pop("products_l1_from_site", None)
        changed = True
    if new_l2 != old_l2:
        p["products_l2"] = new_l2
        changed = True
    if new_from_site != old_from_site:
        if new_from_site:
            p["products_from_site"] = new_from_site
        else:
            p.pop("products_from_site", None)
        changed = True

    # 2. Payments: if OSM > 1 year old & website specifies payments, website leads; else supplement from OSM
    old_pays = list(p.get("payments") or [])
    old_pays_site = list(p.get("payments_from_site") or [])
    ext_pays = list(ext.get("payments") or [])
    pays_osm_backup = p.get("payments_osm_backup")
    if isinstance(pays_osm_backup, list):
        orig_osm_pays = list(pays_osm_backup)
    else:
        old_pays_site_set_init = set(old_pays_site)
        orig_osm_pays = [pk for pk in old_pays if pk not in old_pays_site_set_init]

    if replace_site_data and osm_stale and ext_pays:
        if orig_osm_pays and not isinstance(pays_osm_backup, list):
            p["payments_osm_backup"] = orig_osm_pays
            changed = True
        new_pays = list(dict.fromkeys(ext_pays))
        new_pays_site = list(new_pays)
    else:
        if isinstance(pays_osm_backup, list):
            p.pop("payments_osm_backup", None)
            changed = True
        if replace_site_data:
            new_pays = list(orig_osm_pays)
            new_pays_site = []
            for pk in ext_pays:
                if pk not in new_pays:
                    new_pays.append(pk)
                    new_pays_site.append(pk)
        else:
            new_pays = list(old_pays)
            new_pays_site = list(old_pays_site)
            for pk in ext_pays:
                if pk not in new_pays:
                    new_pays.append(pk)
                    if pk not in new_pays_site:
                        new_pays_site.append(pk)

    if new_pays != old_pays:
        p["payments"] = new_pays
        changed = True
    if new_pays_site != old_pays_site:
        if new_pays_site:
            p["payments_from_site"] = new_pays_site
        else:
            p.pop("payments_from_site", None)
        changed = True
    if ext.get("site_payments_checked") and not p.get("site_payments_checked"):
        p["site_payments_checked"] = True
        changed = True

    # 3. Organic, self-service, PYO, preorder, seasonal flags (tracked in flags_from_site for clean rollback)
    old_flags_site = list(p.get("flags_from_site") or [])
    old_flags_site_set = set(old_flags_site)
    new_flags_site: list[str] = [] if replace_site_data else list(old_flags_site)

    def _sync_bool_flag(flag_key: str, ext_val: bool) -> None:
        nonlocal changed
        if ext_val:
            if not p.get(flag_key):
                p[flag_key] = True
                changed = True
                if flag_key not in new_flags_site:
                    new_flags_site.append(flag_key)
            elif flag_key in old_flags_site_set and flag_key not in new_flags_site:
                new_flags_site.append(flag_key)
        elif replace_site_data and flag_key in old_flags_site_set:
            if p.get(flag_key):
                p[flag_key] = False
                changed = True

    _sync_bool_flag("organic", bool(ext.get("organic")))
    _sync_bool_flag("gmo_free", bool(ext.get("gmo_free")))
    _sync_bool_flag("self_service", bool(ext.get("self_service")))
    _sync_bool_flag("pick_your_own", bool(ext.get("pick_your_own")))
    _sync_bool_flag("preorder", bool(ext.get("preorder") or ext.get("preorder_schedule")))
    _sync_bool_flag("seasonal", bool(ext.get("seasonal_closed") or ext.get("seasonal_note")))

    if ext.get("vacation_notice"):
        if p.get("vacation_notice") != ext.get("vacation_notice"):
            p["vacation_notice"] = ext["vacation_notice"]
            changed = True
    elif replace_site_data and "vacation_notice" in p:
        p.pop("vacation_notice", None)
        changed = True

    if ext.get("directions_hint"):
        if p.get("directions_hint") != ext.get("directions_hint"):
            p["directions_hint"] = ext["directions_hint"]
            changed = True
    elif replace_site_data and "directions_hint" in p and not str(p.get("source") or "").startswith("manual"):
        p.pop("directions_hint", None)
        changed = True

    # Verbal/seasonal hours fallback into `notes` (only when no numeric hours exist & never overwriting OSM notes)
    v_hours_note = ext.get("verbal_hours_note")
    cur_h_obj = p.get("hours") or {}
    has_any_numeric_hours = bool(
        cur_h_obj.get("raw") or cur_h_obj.get("shop") or cur_h_obj.get("from_site") or ext.get("opening_hours")
    )
    if v_hours_note and not has_any_numeric_hours:
        if not p.get("notes") or p.get("notes_from_site"):
            if p.get("notes") != v_hours_note or not p.get("notes_from_site"):
                p["notes"] = v_hours_note
                p["notes_from_site"] = True
                p.pop("notes_i18n", None)
                changed = True
    elif replace_site_data and p.get("notes_from_site"):
        p.pop("notes", None)
        p.pop("notes_from_site", None)
        p.pop("notes_i18n", None)
        changed = True

    old_am = dict(p.get("amenities") or {})
    old_am_site = list(p.get("amenities_from_site") or [])
    new_am = dict(old_am)
    new_am_site: list[str] = []
    if replace_site_data:
        old_am_site_set = set(old_am_site)
        for am_k in ("tasting", "tours", "workshops", "cafe", "playground", "animals", "parking", "restaurant", "buffet", "accommodation", "online_order"):
            if ext.get(am_k):
                if not new_am.get(am_k):
                    new_am[am_k] = True
                    new_am_site.append(am_k)
                elif am_k in old_am_site_set or am_k in ("workshops", "cafe", "playground", "animals", "restaurant", "buffet", "accommodation", "online_order"):
                    new_am_site.append(am_k)
            else:
                if am_k in old_am_site_set or (am_k == "workshops" and new_am.get("workshops")):
                    new_am[am_k] = False
    else:
        new_am_site = list(old_am_site)
        for am_k in ("tasting", "tours", "workshops", "cafe", "playground", "animals", "parking", "restaurant", "buffet", "accommodation", "online_order"):
            if ext.get(am_k) and not new_am.get(am_k):
                new_am[am_k] = True
                if am_k not in new_am_site:
                    new_am_site.append(am_k)

    if new_am != old_am:
        p["amenities"] = new_am
        changed = True
    if new_am_site != old_am_site:
        if new_am_site:
            p["amenities_from_site"] = new_am_site
        else:
            p.pop("amenities_from_site", None)
        changed = True

    # Reversible site_has_shop & takeaway_uncertain handling
    if ext.get("site_has_shop"):
        if not p.get("site_has_shop"):
            p["site_has_shop"] = True
            changed = True
    elif replace_site_data and "site_has_shop" in p:
        p.pop("site_has_shop", None)
        changed = True

    orig_takeaway = (
        bool(p["takeaway_osm_backup"])
        if "takeaway_osm_backup" in p
        else bool(p.get("takeaway_uncertain"))
    )
    desired_takeaway = orig_takeaway if replace_site_data else bool(p.get("takeaway_uncertain"))
    if ext.get("site_has_shop"):
        # Full-featured wineries with an on-site shop or online cart sell bottles directly
        is_winery_point = (
            str(p.get("craft") or "").lower() == "winery"
            or ("wine" in (p.get("products_l2") or []) and str(p.get("craft") or "").lower() != "brewery")
        )
        if is_winery_point:
            desired_takeaway = False
    elif (
        ext.get("hospitality_caution")
        and "producer" in (p.get("categories") or [])
        and "farm_shop" not in (p.get("categories") or [])
    ):
        desired_takeaway = True

    if desired_takeaway != orig_takeaway:
        if p.get("takeaway_osm_backup") != orig_takeaway or "takeaway_osm_backup" not in p:
            p["takeaway_osm_backup"] = orig_takeaway
            changed = True
        if bool(p.get("takeaway_uncertain")) != desired_takeaway:
            p["takeaway_uncertain"] = desired_takeaway
            changed = True
    else:
        if bool(p.get("takeaway_uncertain")) != orig_takeaway:
            p["takeaway_uncertain"] = orig_takeaway
            changed = True
        if "takeaway_osm_backup" in p:
            p.pop("takeaway_osm_backup", None)
            changed = True

    # 4. Safe 24/7 & vending hours propagation (with full reversible rollback)
    cats = list(p.get("categories") or [])
    hours = dict(p.get("hours") or {})
    if replace_site_data:
        if "is_24_7" in old_flags_site_set and p.get("is_24_7"):
            p["is_24_7"] = False
            changed = True
        if "is_vending" in old_flags_site_set and p.get("is_vending"):
            p["is_vending"] = False
            changed = True
        if "cat_vending" in old_flags_site_set and "vending" in cats:
            cats = [c for c in cats if c != "vending"]
            p["categories"] = cats
            changed = True
        if hours.get("self_service_from_site"):
            hours["self_service"] = hours.pop("self_service_osm_backup", None)
            hours.pop("self_service_from_site", None)
            p["hours"] = hours
            changed = True

    site_self_hours = ext.get("self_service_hours")
    name_has_non_247_ratio = bool(re.search(r"(?<!\d)(?:[1-9]|1\d|2[0-3])\s*/\s*7(?!\d)", str(p.get("name") or "")))

    if ext.get("is_24_7"):
        if not p.get("site_mentions_24_7"):
            p["site_mentions_24_7"] = True
            changed = True

        raw_h = str(hours.get("raw") or "").strip()
        self_h = str(hours.get("self_service") or "").strip()
        is_vending_only = ("farm_shop" not in cats and "producer" not in cats)

        has_restricted_raw = bool(raw_h) and not EXPLICIT_247_RE.search(raw_h)
        has_restricted_self = (
            (bool(self_h) and not EXPLICIT_247_RE.search(self_h))
            or (bool(site_self_hours) and not EXPLICIT_247_RE.search(str(site_self_hours)))
        )

        can_promote_247 = (not name_has_non_247_ratio) and (
            (is_vending_only and not has_restricted_raw and not has_restricted_self)
            or (not is_vending_only and bool(ext.get("self_service")) and not has_restricted_self)
        )

        if can_promote_247:
            if not p.get("is_24_7"):
                p["is_24_7"] = True
                changed = True
                if "is_24_7" not in new_flags_site:
                    new_flags_site.append("is_24_7")
            if ext.get("has_vending_machine") or p.get("is_vending"):
                if not p.get("is_vending"):
                    p["is_vending"] = True
                    changed = True
                    if "is_vending" not in new_flags_site:
                        new_flags_site.append("is_vending")
                if "vending" not in cats:
                    cats.append("vending")
                    p["categories"] = cats
                    changed = True
                    if "cat_vending" not in new_flags_site:
                        new_flags_site.append("cat_vending")
            if (ext.get("self_service") or ext.get("has_vending_machine")) and not hours.get("self_service"):
                hours["self_service"] = "24/7"
                hours["self_service_from_site"] = True
                p["hours"] = hours
                changed = True
    elif replace_site_data and "site_mentions_24_7" in p:
        p.pop("site_mentions_24_7", None)
        changed = True

    # 5. Website opening hours, separate vending/self-service hours & seasonal note
    if site_self_hours:
        hours = dict(p.get("hours") or {})
        existing_shop = str(hours.get("shop") or hours.get("raw") or "").strip()
        if (not hours.get("self_service") or hours.get("self_service_from_site") or osm_stale) and site_self_hours != existing_shop:
            if hours.get("self_service") and not hours.get("self_service_from_site") and "self_service_osm_backup" not in hours:
                hours["self_service_osm_backup"] = hours.get("self_service")
            if hours.get("self_service") != site_self_hours or not hours.get("self_service_from_site"):
                hours["self_service"] = site_self_hours
                hours["self_service_from_site"] = True
                p["hours"] = hours
                changed = True
            if ext.get("has_vending_machine") and not p.get("is_vending"):
                p["is_vending"] = True
                if "is_vending" not in new_flags_site:
                    new_flags_site.append("is_vending")
                cats = list(p.get("categories") or [])
                if "vending" not in cats:
                    cats.append("vending")
                    p["categories"] = cats
                    if "cat_vending" not in new_flags_site:
                        new_flags_site.append("cat_vending")
                changed = True

    if new_flags_site != old_flags_site:
        if new_flags_site:
            p["flags_from_site"] = new_flags_site
        else:
            p.pop("flags_from_site", None)
        changed = True

    site_hours = ext.get("opening_hours")
    site_hours_is_concrete = bool(site_hours and str(site_hours).strip().lower() != "by appointment")
    hours = dict(p.get("hours") or {})
    hours_backup = hours.get("osm_backup") if isinstance(hours.get("osm_backup"), dict) else None
    has_osm_hours = bool(hours.get("raw") or hours.get("shop"))
    osm_hours_is_by_appt = bool(
        has_osm_hours
        and str(hours.get("shop") or hours.get("raw") or "").strip().lower() == "by appointment"
    )

    if site_hours:
        if (osm_stale or osm_hours_is_by_appt) and site_hours_is_concrete:
            # OSM > 1 year old & website has a concrete schedule -> website is primary
            if has_osm_hours and hours_backup is None:
                hours["osm_backup"] = {
                    "raw": hours.get("raw"),
                    "shop": hours.get("shop"),
                }
            if hours.get("raw") is not None or hours.get("shop") is not None or hours.get("from_site") != site_hours:
                hours["raw"] = None
                hours["shop"] = None
                hours["from_site"] = site_hours
                p["hours"] = hours
                changed = True
        elif not has_osm_hours:
            # No OSM hours (or previously overridden): if OSM is fresh or site only has "by appointment", restore OSM backup if any
            if hours_backup is not None and (not osm_stale or not site_hours_is_concrete):
                hours["raw"] = hours_backup.get("raw")
                hours["shop"] = hours_backup.get("shop")
                hours.pop("osm_backup", None)
                hours.pop("from_site", None)
                p["hours"] = hours
                changed = True
            elif hours.get("from_site") != site_hours:
                hours["from_site"] = site_hours
                p["hours"] = hours
                changed = True
    elif replace_site_data and (hours.get("from_site") or hours_backup is not None):
        hours.pop("from_site", None)
        if hours_backup is not None:
            hours["raw"] = hours_backup.get("raw")
            hours["shop"] = hours_backup.get("shop")
            hours.pop("osm_backup", None)
        p["hours"] = hours
        changed = True

    # Consistency guard: if all concrete timed schedules on the point are restricted (none is 24/7), clear is_24_7
    hours_final = p.get("hours") or {}
    concrete_timed_hours = [
        str(hours_final.get(hk) or "").strip()
        for hk in ("self_service", "shop", "raw", "from_site")
        if re.search(r"\d{1,2}:\d{2}|24\s*/\s*7", str(hours_final.get(hk) or ""))
    ]
    if p.get("is_24_7") and concrete_timed_hours and not any(EXPLICIT_247_RE.search(hv) for hv in concrete_timed_hours):
        p["is_24_7"] = False
        if "is_24_7" in (p.get("flags_from_site") or []):
            rem_f = [f for f in p["flags_from_site"] if f != "is_24_7"]
            if rem_f:
                p["flags_from_site"] = rem_f
            else:
                p.pop("flags_from_site", None)
        changed = True

    ps = ext.get("preorder_schedule")
    if isinstance(ps, dict) and ps:
        if p.get("preorder_schedule") != ps:
            p["preorder_schedule"] = ps
            changed = True
    elif replace_site_data and "preorder_schedule" in p:
        p.pop("preorder_schedule", None)
        changed = True

    d_areas = list(ext.get("delivery_areas") or [])
    if d_areas:
        if p.get("delivery_areas") != d_areas:
            p["delivery_areas"] = d_areas
            changed = True
    elif replace_site_data and "delivery_areas" in p:
        p.pop("delivery_areas", None)
        changed = True

    d_fee = bool(ext.get("delivery_fee"))
    if d_fee:
        if not p.get("delivery_fee"):
            p["delivery_fee"] = True
            changed = True
    elif replace_site_data and "delivery_fee" in p:
        p.pop("delivery_fee", None)
        changed = True

    o_methods = list(ext.get("order_methods") or [])
    if o_methods:
        if p.get("order_methods") != o_methods:
            p["order_methods"] = o_methods
            changed = True
    elif replace_site_data and "order_methods" in p:
        p.pop("order_methods", None)
        changed = True

    seasonal_note = ext.get("seasonal_note")
    if seasonal_note:
        hours = dict(p.get("hours") or {})
        if hours.get("seasonal_note") != seasonal_note:
            hours["seasonal_note"] = seasonal_note
            p["hours"] = hours
            changed = True
    elif replace_site_data and "seasonal_note" in (p.get("hours") or {}):
        hours = dict(p.get("hours") or {})
        hours.pop("seasonal_note", None)
        p["hours"] = hours
        changed = True

    # 6. Website address & phone (if OSM > 1 year old, website leads when present & plausible; else supplement from OSM)
    site_addr = _select_best_site_address_for_point(p, ext)
    site_phone = (site_addr.get("phone") if isinstance(site_addr, dict) else None) or ext.get("phone")
    contacts = dict(p.get("contacts") or {})
    if site_phone:
        cur_phone = contacts.get("phone")
        if not cur_phone or contacts.get("phone_from_site"):
            if cur_phone != site_phone or not contacts.get("phone_from_site"):
                contacts["phone"] = site_phone
                contacts["phone_from_site"] = True
                p["contacts"] = contacts
                changed = True
        elif osm_stale:
            if re.sub(r"\D", "", str(cur_phone)) != re.sub(r"\D", "", str(site_phone)):
                contacts.setdefault("osm_phone_backup", cur_phone)
                contacts["phone"] = site_phone
                contacts["phone_from_site"] = True
                p["contacts"] = contacts
                changed = True
    elif replace_site_data and contacts.get("phone_from_site"):
        contacts["phone"] = contacts.pop("osm_phone_backup", None)
        contacts.pop("phone_from_site", None)
        p["contacts"] = contacts
        changed = True

    addr = dict(p.get("address") or {})
    orig_addr = (
        dict(addr["osm_backup"])
        if isinstance(addr.get("osm_backup"), dict)
        else {
            "street": addr.get("street"),
            "postcode": addr.get("postcode"),
            "city": addr.get("city"),
            "formatted": addr.get("formatted"),
        }
    )
    if isinstance(site_addr, dict) and site_addr.get("formatted"):
        base_addr = orig_addr if (addr.get("from_site") and isinstance(addr.get("osm_backup"), dict)) else addr
        cur_street = str(base_addr.get("street") or "").strip()
        cur_has_num = bool(re.search(r"(?:\d|s\.?n\.?c\.?)", cur_street, re.I))
        site_street = str(site_addr.get("street") or "").strip()
        site_has_num = bool(re.search(r"(?:\d|s\.?n\.?c\.?)", site_street, re.I))

        def _ensure_addr_backup(target: dict[str, Any]) -> None:
            if not target.get("from_site") and not isinstance(target.get("osm_backup"), dict):
                target["osm_backup"] = dict(orig_addr)

        if osm_stale and _site_address_is_complete_and_plausible(base_addr, site_addr):
            _ensure_addr_backup(addr)
            new_pc = site_addr.get("postcode")
            new_city = site_addr.get("city")
            new_street = site_street
            city_part = " ".join(x for x in (new_pc, new_city) if x)
            new_formatted = ", ".join(x for x in (new_street, city_part) if x) or site_addr["formatted"]
            if addr.get("formatted") != new_formatted or addr.get("city") != new_city or not addr.get("from_site"):
                addr["street"] = new_street or None
                addr["postcode"] = new_pc or None
                addr["city"] = new_city or None
                addr["formatted"] = new_formatted
                addr["from_site"] = True
                p["address"] = addr
                changed = True
        elif not base_addr.get("formatted") or _is_bare_postcode_or_city(base_addr):
            _ensure_addr_backup(addr)
            new_pc = site_addr.get("postcode") or base_addr.get("postcode")
            new_city = site_addr.get("city") or base_addr.get("city")
            new_street = site_street or cur_street
            city_part = " ".join(x for x in (new_pc, new_city) if x)
            new_formatted = ", ".join(x for x in (new_street, city_part) if x) or site_addr["formatted"]
            if addr.get("formatted") != new_formatted or addr.get("city") != new_city or not addr.get("from_site"):
                addr["street"] = new_street or None
                addr["postcode"] = new_pc or None
                addr["city"] = new_city or None
                addr["formatted"] = new_formatted
                addr["from_site"] = True
                p["address"] = addr
                changed = True
        elif (
            not base_addr.get("postcode")
            or not base_addr.get("city")
            or not cur_street
            or (not cur_has_num and site_has_num)
            or re.fullmatch(r"\d+[a-zA-Z]?(?:\s*[-/]\s*\d+[a-zA-Z]?)?", cur_street)
        ):
            is_num_only = bool(re.fullmatch(r"\d+[a-zA-Z]?(?:\s*[-/]\s*\d+[a-zA-Z]?)?", cur_street))
            if not cur_street or is_num_only:
                street_val = site_street
            elif not cur_has_num and site_has_num and cur_street.lower() in site_street.lower():
                street_val = site_street
            else:
                street_val = cur_street
            new_pc = base_addr.get("postcode") or site_addr.get("postcode")
            new_city = base_addr.get("city") or site_addr.get("city")
            city_part = " ".join(x for x in (new_pc, new_city) if x)
            new_formatted = ", ".join(x for x in (street_val, city_part) if x) or site_addr["formatted"]
            if new_formatted != addr.get("formatted") or not addr.get("from_site"):
                _ensure_addr_backup(addr)
                addr["street"] = street_val
                addr["postcode"] = new_pc
                addr["city"] = new_city
                addr["formatted"] = new_formatted
                addr["from_site"] = True
                p["address"] = addr
                changed = True
    elif replace_site_data and addr.get("from_site"):
        if isinstance(addr.get("osm_backup"), dict):
            b = addr.pop("osm_backup")
            addr["street"] = b.get("street")
            addr["postcode"] = b.get("postcode")
            addr["city"] = b.get("city")
            addr["formatted"] = b.get("formatted")
        else:
            addr["street"] = None
            addr["postcode"] = None
            addr["city"] = None
            addr["formatted"] = None
        addr.pop("from_site", None)
        p["address"] = addr
        changed = True

    # 7. Keep data_quality score consistent with enriched fields
    recompute_data_quality(p)
    after_point_snapshot = json.dumps(p, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    changed = (after_point_snapshot != orig_point_snapshot)

    return changed, newly_added


def strip_site_enrichment_from_point(p: dict[str, Any]) -> bool:
    """Clear stale website-extracted tags/hours/payments when a website link is hidden as dead/soft-404/parked."""
    changed, _ = apply_enrichment_to_point(p, {}, replace_site_data=True)
    for k in ("site_has_shop", "site_payments_checked", "site_mentions_24_7"):
        if k in p:
            p.pop(k, None)
            changed = True
    return changed


def recompute_data_quality(p: dict[str, Any]) -> bool:
    """Recompute data_quality deterministically from current point fields. Returns True if changed."""
    addr_obj = p.get("address") or {}
    hours_obj = p.get("hours") or {}
    contacts_obj = p.get("contacts") or {}
    has_address = bool(addr_obj.get("formatted"))
    has_hours = bool(
        hours_obj.get("raw")
        or hours_obj.get("shop")
        or hours_obj.get("self_service")
        or hours_obj.get("from_site")
        or p.get("preorder_schedule")
    )
    site_url = contacts_obj.get("website")
    has_contact = bool(contacts_obj.get("phone") or (site_url and not is_social_or_messenger_url(site_url)))
    has_confirmed_products = bool(p.get("products_confirmed") or p.get("products_from_site"))
    q_score = (
        (25 if has_address else 0)
        + (25 if has_hours else 0)
        + (25 if has_contact else 0)
        + (25 if has_confirmed_products else (10 if p.get("products_l2") else 0))
    )
    new_dq = {
        "score": q_score,
        "has_address": has_address,
        "has_hours": has_hours,
        "has_contact": has_contact,
        "has_confirmed_products": has_confirmed_products,
    }
    if p.get("data_quality") != new_dq:
        p["data_quality"] = new_dq
        return True
    return False


def normalize_point_hygiene(p: dict[str, Any]) -> None:
    """Normalize legacy categories (decouple vending_247 from non-vending shops) and website URLs."""
    cats = list(p.get("categories") or [])
    if "vending_247" in cats:
        cats = [c for c in cats if c != "vending_247"]
        if p.get("is_vending") and "vending" not in cats:
            cats.append("vending")
        if not cats:
            cats.append("vending" if p.get("is_vending") else "farm_shop")
        p["categories"] = cats

    contacts = p.get("contacts") or {}
    raw_url = contacts.get("website")
    if raw_url:
        norm = clean_url(raw_url)
        if norm != raw_url:
            contacts["website"] = norm
            p["contacts"] = contacts


def load_cache() -> dict[str, Any]:
    if not CACHE_FILE.exists():
        return {}
    try:
        return json.loads(CACHE_FILE.read_text(encoding="utf-8"))
    except Exception as exc:
        print(f"  [!] Кэш {CACHE_FILE} повреждён ({exc}), начинаем с пустого кэша.", flush=True)
        return {}


def prune_cache(cache: dict[str, Any], active_urls: set[str], now: datetime | None = None) -> int:
    """Remove cache entries that are no longer referenced by any point and older than ORPHAN_PRUNE_DAYS."""
    ref_now = now or utc_now()
    cutoff = timedelta(days=ORPHAN_PRUNE_DAYS)
    to_remove = []
    for url, entry in cache.items():
        if url in active_urls:
            continue
        checked_at = entry.get("checked_at") if isinstance(entry, dict) else None
        if not checked_at:
            to_remove.append(url)
            continue
        try:
            dt = datetime.strptime(checked_at, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
            if (ref_now - dt) > cutoff:
                to_remove.append(url)
        except Exception:
            to_remove.append(url)
    for url in to_remove:
        cache.pop(url, None)
    return len(to_remove)


def atomic_write_text(path: Path, text: str) -> None:
    """Write text atomically via a same-directory temp file + os.replace() to prevent truncated files."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(text)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_path, path)
    except Exception:
        tmp_path.unlink(missing_ok=True)
        raise


def save_json(path: Path, data: Any, compact: bool = False) -> None:
    if compact:
        text = json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n"
    else:
        text = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    atomic_write_text(path, text)


def _point_missing_priority(p: dict[str, Any]) -> tuple[int, bool]:
    """Compute enrichment urgency score and whether the point is already complete."""
    hours_obj = p.get("hours") or {}
    addr_obj = p.get("address") or {}
    contacts_obj = p.get("contacts") or {}
    has_products = bool(p.get("products_l2"))
    has_hours = bool(
        hours_obj.get("raw")
        or hours_obj.get("shop")
        or hours_obj.get("self_service")
        or hours_obj.get("from_site")
        or p.get("preorder_schedule")
    )
    has_address = bool(addr_obj.get("formatted")) and not _is_bare_postcode_or_city(addr_obj)
    has_payments = bool(p.get("payments"))
    has_phone = bool(contacts_obj.get("phone"))

    prio = 0
    if not has_products:
        prio += 12
    if not has_hours:
        prio += 10
    if not has_address:
        prio += 10
    if not has_phone:
        prio += 6
    if not has_payments:
        prio += 4
    is_complete = has_products and has_hours and has_address and has_phone and has_payments
    return prio, is_complete


def _load_notes_cache() -> dict[str, dict[str, str]]:
    if not NOTES_CACHE_FILE.exists():
        return {}
    try:
        raw = json.loads(NOTES_CACHE_FILE.read_text(encoding="utf-8"))
        return raw if isinstance(raw, dict) else {}
    except Exception as exc:
        print(f"  [!] Кэш переводов {NOTES_CACHE_FILE} повреждён ({exc}), начинаем с пустого.", flush=True)
        return {}


def _deepl_translate_batch(
    texts: list[str],
    target_lang: str,
    api_key: str,
    timeout_sec: int = 20,
) -> list[str] | None:
    """Translate a batch of strings via DeepL Free/Pro API. Returns list of translations or None on quota/error."""
    deepl_target = DEEPL_LANG_MAP.get(target_lang.lower())
    if not deepl_target or not texts or not api_key:
        return None
    endpoint = (
        "https://api-free.deepl.com/v2/translate"
        if api_key.endswith(":fx")
        else "https://api.deepl.com/v2/translate"
    )
    payload = json.dumps({
        "text": texts,
        "target_lang": deepl_target,
    }).encode("utf-8")
    req = urllib.request.Request(
        endpoint,
        data=payload,
        method="POST",
        headers={
            "Authorization": f"DeepL-Auth-Key {api_key}",
            "Content-Type": "application/json",
            "User-Agent": USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout_sec) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
        items = data.get("translations") or []
        if len(items) != len(texts):
            return None
        return [str(it.get("text") or "").strip() for it in items]
    except urllib.error.HTTPError as exc:
        if exc.code == 456:
            print("  [deepl] Достигнут месячный лимит DeepL (HTTP 456) — сохраняем уже переведённое.", flush=True)
        elif exc.code == 403:
            print("  [deepl] Ошибка авторизации DeepL (HTTP 403) — проверьте DEEPL_API_KEY.", flush=True)
        else:
            print(f"  [deepl] HTTP {exc.code}: {exc}", flush=True)
        return None
    except Exception as exc:
        print(f"  [deepl] Сбой запроса: {exc}", flush=True)
        return None


def translate_points_notes_with_cache(
    points: list[dict[str, Any]],
    target_langs: list[str],
    api_key: str,
    char_budget: int = DEFAULT_TRANSLATE_CHAR_BUDGET,
    dry_run: bool = False,
) -> tuple[int, int]:
    """
    Populate `notes_i18n` on points from persistent `data/notes_i18n_cache.json`.
    When `api_key` is provided (DEEPL_API_KEY), translates uncached unique `notes` in batches
    up to `char_budget` chars per run without overwriting native OSM `description:<lang>` tags.
    Returns (applied_points_count, newly_translated_pairs).
    """
    notes_cache = _load_notes_cache()
    valid_langs = [lg for lg in target_langs if lg in DEEPL_LANG_MAP]
    if not valid_langs:
        valid_langs = list(DEFAULT_TRANSLATE_LANGS)

    # Collect unique raw notes across current points
    unique_notes: list[str] = []
    seen_notes: set[str] = set()
    for p in points:
        raw = str(p.get("notes") or "").strip()
        if not raw or len(raw) < 3 or len(raw) > 800:
            continue
        if raw not in seen_notes:
            seen_notes.add(raw)
            unique_notes.append(raw)

    newly_translated = 0
    chars_used = 0
    cache_dirty = False

    if api_key and unique_notes and char_budget > 0:
        quota_hit = False
        for lang in valid_langs:
            if quota_hit or chars_used >= char_budget:
                break
            missing_for_lang: list[str] = []
            for raw in unique_notes:
                cached_map = notes_cache.get(raw)
                if cached_map and cached_map.get(lang):
                    continue
                if chars_used + len(raw) > char_budget and missing_for_lang:
                    break
                if chars_used + len(raw) <= char_budget:
                    missing_for_lang.append(raw)
                    chars_used += len(raw)
            if not missing_for_lang:
                continue

            for idx in range(0, len(missing_for_lang), 40):
                batch = missing_for_lang[idx: idx + 40]
                translated_batch = _deepl_translate_batch(batch, lang, api_key)
                if translated_batch is None:
                    quota_hit = True
                    break
                for src_txt, tr_txt in zip(batch, translated_batch):
                    if tr_txt:
                        notes_cache.setdefault(src_txt, {})[lang] = tr_txt
                        newly_translated += 1
                        cache_dirty = True

        if cache_dirty and not dry_run:
            save_json(NOTES_CACHE_FILE, notes_cache, compact=True)
        if newly_translated:
            print(
                f"  [deepl] Переведено новых пар (текст×язык): {newly_translated} (~{chars_used} симв., кэш: {len(notes_cache)} строк)",
                flush=True,
            )

    applied_points = 0
    for p in points:
        raw = str(p.get("notes") or "").strip()
        if not raw:
            continue
        cached_map = notes_cache.get(raw)
        if not cached_map:
            continue
        cur_i18n = dict(p.get("notes_i18n") or {})
        pt_changed = False
        for lang, tr_txt in cached_map.items():
            if tr_txt and not cur_i18n.get(lang):
                cur_i18n[lang] = tr_txt
                pt_changed = True
        if pt_changed:
            p["notes_i18n"] = cur_i18n
            applied_points += 1

    return applied_points, newly_translated


def _point_has_non_site_products(p: dict[str, Any]) -> bool:
    """Return True if the point already has product descriptions from OSM/manual data (excluding site-scraped tags)."""
    if p.get("price_list"):
        return True
    if p.get("products_confirmed") or p.get("products_inferred"):
        return True
    pb = p.get("products_osm_backup")
    if isinstance(pb, dict) and (pb.get("confirmed") or pb.get("inferred") or pb.get("l1")):
        return True
    site_set = set(p.get("products_from_site") or [])
    non_site_l2 = [k for k in (p.get("products_l2") or []) if k not in site_set]
    if non_site_l2:
        return True
    site_l1_set = set(p.get("products_l1_from_site") or [])
    non_site_l1 = [k for k in (p.get("products_l1") or []) if k not in site_l1_set]
    return bool(non_site_l1)


def main() -> None:
    parser = argparse.ArgumentParser(description="RootFaro Website Bot-Enricher v1.65")
    parser.add_argument("--limit", type=int, default=250, help="Максимум новых сайтов за один запуск")
    parser.add_argument("--workers", type=int, default=16, help="Количество потоков")
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_SEC, help="Таймаут HTTP-запроса (сек)")
    parser.add_argument("--max-minutes", type=float, default=0.0, help="Мягкий лимит времени работы в минутах (0 = без лимита)")
    parser.add_argument("--country", default="", help="Фильтр по ISO-коду страны (например, DE)")
    parser.add_argument("--region", default="", help="Фильтр по одному или нескольким region_id через запятую")
    parser.add_argument("--url", default="", help="Точечная проверка одного URL или домена (например, hof-wahlkamp.de)")
    parser.add_argument("--force", action="store_true", help="Игнорировать TTL кэша для выбранных сайтов")
    parser.add_argument("--dry-run", action="store_true", help="Проверить сайты без записи файлов на диск")
    parser.add_argument("--translate-langs", default="", help="Языки перевода notes через DeepL (например, ru,en,de,uk,nl,fr или all)")
    parser.add_argument("--translate-char-budget", type=int, default=DEFAULT_TRANSLATE_CHAR_BUDGET, help="Лимит символов DeepL за запуск")
    args = parser.parse_args()

    run_started = time.monotonic()
    points: list[dict[str, Any]] = []
    orig_country_snapshots: dict[str, str] = {}
    country_updated_at: dict[str, str] = {}
    updated_at_val = utc_now_iso()
    shard_files = sorted(COUNTRIES_DIR.glob("*.json")) if COUNTRIES_DIR.exists() else []
    if shard_files:
        for sf in shard_files:
            try:
                raw_txt = sf.read_text(encoding="utf-8")
                sp = json.loads(raw_txt)
                pts = sp.get("points", []) if isinstance(sp, dict) else sp
                cc_key = str((sp.get("country") if isinstance(sp, dict) else "") or sf.stem).upper()
                orig_country_snapshots[cc_key] = json.dumps(pts, ensure_ascii=False, separators=(",", ":"))
                if isinstance(sp, dict) and sp.get("updated_at"):
                    country_updated_at[cc_key] = sp["updated_at"]
                    updated_at_val = sp["updated_at"]
                points.extend(pts)
            except Exception as exc:
                print(f"  [!] Не удалось прочитать шард {sf.name}: {exc}", flush=True)
    elif ALL_POINTS_FILE.exists():
        payload = json.loads(ALL_POINTS_FILE.read_text(encoding="utf-8"))
        points = payload.get("points", []) if isinstance(payload, dict) else payload
        if isinstance(payload, dict) and payload.get("updated_at"):
            updated_at_val = payload["updated_at"]
    else:
        print("Файлы data/countries/*.json не найдены — пропускаем обогащение.")
        return

    cache = load_cache()
    ref_now = utc_now()

    _clean_country_arg = re.sub(r"[\u200b-\u200f\ufeff\u00a0]", "", args.country or "")
    filter_countries = {
        c.strip().upper()
        for c in re.split(r"[,\s;]+", _clean_country_arg.strip())
        if c.strip()
    }
    filter_regions = {
        r.strip().lower()
        for r in re.split(r"[,\s;]+", (args.region or "").strip())
        if r.strip()
    }
    raw_url_arg = re.sub(r"^(?:enrich_url|url|site|domain)\s*[:=]\s*", "", (args.url or "").strip(), flags=re.I).strip(" \"'<>")
    filter_url = re.sub(r"^https?://", "", raw_url_arg.lower()).removeprefix("www.").rstrip("/")
    effective_force = bool(args.force or filter_url)
    active_urls: set[str] = set()
    url_candidates: dict[str, dict[str, Any]] = {}
    url_target_before: dict[str, dict[str, Any]] = {}

    for p in points:
        normalize_point_hygiene(p)
        url = (p.get("contacts") or {}).get("website")
        if url:
            active_urls.add(url)
        if not url or should_skip_url(url):
            continue
        if filter_url:
            norm_u = re.sub(r"^https?://", "", url.lower()).removeprefix("www.").rstrip("/")
            norm_u_idna = _to_idna_host(urllib.parse.urlparse(url).hostname or "").removeprefix("www.")
            filter_idna = _to_idna_host(filter_url.split("/", 1)[0]).removeprefix("www.")
            norm_u_compact = re.sub(r"[-_]", "", norm_u_idna)
            filter_compact = re.sub(r"[-_]", "", filter_idna)
            cached_redir = str((cache.get(url) or {}).get("redirect_to") or "").lower()
            matched_url = (
                (filter_url in norm_u)
                or bool(filter_idna and filter_idna in norm_u_idna)
                or bool(filter_compact and len(filter_compact) >= 5 and filter_compact in norm_u_compact)
                or bool(cached_redir and (filter_url in cached_redir or (filter_compact and filter_compact in re.sub(r"[-_]", "", cached_redir))))
            )
            if not matched_url:
                continue
            url_target_before[str(p.get("id") or url)] = {
                "name": p.get("name"),
                "url": url,
                "products_confirmed": list(p.get("products_confirmed") or []),
                "products_inferred": list(p.get("products_inferred") or []),
                "products_from_site": list(p.get("products_from_site") or []),
                "products_l2": list(p.get("products_l2") or []),
                "payments": list(p.get("payments") or []),
                "hours": dict(p.get("hours") or {}),
                "phone": (p.get("contacts") or {}).get("phone"),
                "address": (p.get("address") or {}).get("formatted"),
                "preorder_schedule": p.get("preorder_schedule"),
                "delivery_areas": list(p.get("delivery_areas") or []),
                "order_methods": list(p.get("order_methods") or []),
            }
        else:
            if filter_countries and str(p.get("country") or "").upper() not in filter_countries:
                continue
            if filter_regions and str(p.get("region_id") or "").strip().lower() not in filter_regions:
                continue

        miss_prio, pt_complete = _point_missing_priority(p)
        if str(p.get("source") or "").startswith("manual"):
            miss_prio += 20
        info = url_candidates.get(url)
        if info is None:
            url_candidates[url] = {
                "prio": miss_prio,
                "complete": pt_complete,
                "country": str(p.get("country") or "").upper(),
            }
        else:
            if miss_prio > info["prio"]:
                info["prio"] = miss_prio
            if not pt_complete:
                info["complete"] = False
            if not info["country"] and p.get("country"):
                info["country"] = str(p.get("country") or "").upper()

    url_priority: dict[str, int] = {}
    url_country: dict[str, str] = {}
    skipped_complete_fresh = 0

    for url, info in url_candidates.items():
        in_cache = url in cache
        if not effective_force and in_cache and is_cache_fresh(cache[url], now=ref_now, is_complete=info["complete"]):
            if info["complete"] and cache[url].get("status") == "ok":
                skipped_complete_fresh += 1
            continue

        prio = int(info["prio"])
        if not in_cache:
            # Never-checked sites go first to clear empty cards and catch dead/hijacked/non-direct domains fast
            prio += 25
        else:
            prev_entry = cache[url] or {}
            prev_st = prev_entry.get("status")
            prev_dead = int(prev_entry.get("dead_count") or 0)
            if prev_st in ("dead", "ssl_error") and _entry_fail_count(prev_entry) < HIDE_LINK_FAIL_THRESHOLD:
                prio += 15  # Quickly confirm 1st-time failures so broken links are hidden
            elif prev_dead >= DEAD_BACKOFF_THRESHOLD:
                prio -= 15

        url_priority[url] = prio
        if info["country"]:
            url_country[url] = info["country"]

    total_queue = len(url_priority)
    to_fetch = [
        u for u, _ in sorted(url_priority.items(), key=lambda kv: kv[1], reverse=True)[: args.limit]
    ]
    remaining_queue = max(0, total_queue - len(to_fetch))

    print(
        f"=== RootFaro Bot-Enricher v1.65: в очереди {total_queue}, берём {len(to_fetch)}, "
        f"останется {remaining_queue} (в кэше: {len(cache)}, пропущено полных свежих: {skipped_complete_fresh}) ===",
        flush=True,
    )
    if args.dry_run:
        print("Режим --dry-run: файлы на диск записываться не будут.", flush=True)

    checked_now = 0
    ok_now = 0
    social_now = 0
    directory_now = 0
    non_direct_now = 0
    under_construction_now = 0
    parked_now = 0
    dead_now = 0
    ssl_now = 0
    blocked_now = 0
    error_now = 0
    stopped_by_deadline = False

    if to_fetch:
        fetch_started = time.monotonic()
        deadline = (run_started + args.max_minutes * 60.0) if args.max_minutes and args.max_minutes > 0 else None
        # Warm shared SSLContext once on main thread before spawning workers
        _get_shared_ssl_context()

        url_iter = iter(to_fetch)
        max_in_flight = max(1, args.workers)
        in_flight: dict[concurrent.futures.Future[dict[str, Any]], str] = {}

        with concurrent.futures.ThreadPoolExecutor(max_workers=max_in_flight) as pool:
            def _fill_pool() -> None:
                nonlocal stopped_by_deadline
                while len(in_flight) < max_in_flight:
                    base_timeout = max(args.timeout, 15) if filter_url else args.timeout
                    eff_timeout = base_timeout
                    if deadline is not None:
                        remaining_sec = deadline - time.monotonic()
                        if remaining_sec <= 2.0:
                            stopped_by_deadline = True
                            break
                        eff_timeout = max(2, min(base_timeout, int(remaining_sec)))
                    try:
                        nxt_url = next(url_iter)
                    except StopIteration:
                        break
                    fut = pool.submit(fetch_and_analyze, nxt_url, eff_timeout, url_country.get(nxt_url, ""), False, bool(filter_url))
                    in_flight[fut] = nxt_url

            _fill_pool()
            while in_flight:
                if deadline is not None and time.monotonic() >= deadline:
                    stopped_by_deadline = True
                    for pending_fut in list(in_flight.keys()):
                        if pending_fut.cancel():
                            in_flight.pop(pending_fut, None)
                    if not in_flight:
                        break
                done_futs, _ = concurrent.futures.wait(
                    in_flight.keys(),
                    return_when=concurrent.futures.FIRST_COMPLETED,
                )
                for fut in done_futs:
                    url = in_flight.pop(fut)
                    try:
                        res = fut.result()
                    except Exception as exc:
                        res = {
                            "status": "error",
                            "error": str(exc),
                            "checked_at": utc_now_iso(),
                            "extracted": {},
                        }

                    prev_entry = cache.get(url) or {}
                    prev_ext = prev_entry.get("extracted") or {}
                    prev_fails = _entry_fail_count(prev_entry)
                    st = res.get("status")

                    prev_err_cnt = int(prev_entry.get("error_count") or (1 if prev_entry.get("status") == "error" else 0))

                    if st == "ok":
                        res["fail_count"] = 0
                        res["dead_count"] = 0
                        res["error_count"] = 0
                        ok_now += 1
                    elif st == "social_redirect":
                        res["fail_count"] = 0
                        res["dead_count"] = 0
                        res["error_count"] = 0
                        if not res.get("extracted") and prev_ext:
                            res["extracted"] = prev_ext
                        social_now += 1
                    elif st == "directory":
                        res["fail_count"] = 0
                        res["error_count"] = 0
                        directory_now += 1
                    elif st == "non_direct":
                        res["fail_count"] = 0
                        res["error_count"] = 0
                        non_direct_now += 1
                    elif st == "dead":
                        step = HIDE_LINK_FAIL_THRESHOLD if res.get("confirmed_fail") else 1
                        eff_prev_fails = max(prev_fails, 1 if prev_err_cnt >= 1 else 0)
                        new_fails = max(eff_prev_fails + 1, step)
                        res["fail_count"] = new_fails
                        res["dead_count"] = int(prev_entry.get("dead_count") or 0) + 1
                        if new_fails < HIDE_LINK_FAIL_THRESHOLD and prev_ext:
                            res["extracted"] = prev_ext
                        dead_now += 1
                    elif st == "ssl_error":
                        step = HIDE_LINK_FAIL_THRESHOLD if res.get("confirmed_fail") else 1
                        eff_prev_fails = max(prev_fails, 1 if prev_err_cnt >= 1 else 0)
                        new_fails = max(eff_prev_fails + 1, step)
                        res["fail_count"] = new_fails
                        res["dead_count"] = int(prev_entry.get("dead_count") or 0) + 1
                        if new_fails < HIDE_LINK_FAIL_THRESHOLD and prev_ext:
                            res["extracted"] = prev_ext
                        ssl_now += 1
                    elif st == "under_construction":
                        res["fail_count"] = prev_fails + 1
                        under_construction_now += 1
                    elif st == "parked":
                        res["fail_count"] = prev_fails + 1
                        parked_now += 1
                    elif st == "blocked_ssrf":
                        res["fail_count"] = prev_fails + 1
                        blocked_now += 1
                    else:
                        new_err_cnt = prev_err_cnt + 1
                        res["fail_count"] = prev_fails
                        res["dead_count"] = int(prev_entry.get("dead_count") or 0)
                        res["error_count"] = new_err_cnt
                        if new_err_cnt < ERROR_HIDE_THRESHOLD and not res.get("extracted") and prev_ext:
                            res["extracted"] = prev_ext
                        error_now += 1

                    cache[url] = res
                    checked_now += 1
                _fill_pool()

        remaining_queue = max(0, total_queue - checked_now)
        fetch_elapsed = max(0.01, time.monotonic() - fetch_started)
        rate = checked_now / fetch_elapsed
        pruned = prune_cache(cache, active_urls)
        if not args.dry_run:
            cache_to_save = {k: {ek: ev for ek, ev in v.items() if not ek.startswith("_diag_")} if isinstance(v, dict) else v for k, v in cache.items()}
            save_json(CACHE_FILE, cache_to_save, compact=True)
        print(
            f"  Проверено сейчас: {checked_now} за {fetch_elapsed:.1f}с ({rate:.1f} сайтов/с"
            + (", стоп по --max-minutes" if stopped_by_deadline else "")
            + f") — живых: {ok_now}, соцсети: {social_now}, каталоги: {directory_now}, "
            f"не прямые: {non_direct_now}, в разработке: {under_construction_now}, парковка/казино: {parked_now}, не работают: {dead_now}, "
            f"битый SSL: {ssl_now}, заблокировано SSRF: {blocked_now}, временные ошибки: {error_now}"
            + (f", очищено старых из кэша: {pruned}" if pruned else ""),
            flush=True,
        )

    enriched_points_count = 0
    newly_added_products = 0
    dead_site_points: list[dict[str, str]] = []
    under_construction_site_points: list[dict[str, str]] = []
    review_broken_with_products: list[dict[str, Any]] = []
    ssl_site_points: list[dict[str, str]] = []
    directory_site_points: list[dict[str, str]] = []
    excluded_non_direct_points: list[dict[str, str]] = []
    pending_recheck_points = 0
    kept_points: list[dict[str, Any]] = []

    for p in points:
        normalize_point_hygiene(p)
        contacts = p.get("contacts") or {}
        url = contacts.get("website")
        if url and is_directory_domain(url) and url not in cache:
            directory_site_points.append({"id": p.get("id", ""), "name": p.get("name", ""), "url": url})
            contacts["website"] = None
            p["contacts"] = contacts
            strip_site_enrichment_from_point(p)
            recompute_data_quality(p)
            kept_points.append(p)
            continue
        if not url or url not in cache:
            recompute_data_quality(p)
            kept_points.append(p)
            continue
        c = cache[url]
        st = "directory" if is_directory_domain(url) else c.get("status")
        if filter_url and url in url_candidates and st != "ok":
            pid_key = str(p.get("id") or url)
            print(f"\n--- DIAGNOSTIC [--url {filter_url}] {p.get('name')} ({pid_key}) ---", flush=True)
            print(
                f"  URL: {url} | STATUS={st} | HTTP={c.get('http_code')} | "
                f"reason={c.get('reason')} | redirect_to={c.get('redirect_to')} | error={c.get('error')}",
                flush=True,
            )

        # Confirmed non-direct site (aggregator, B2B/online-only without retail, wide retail distribution): exclude point
        if st == "non_direct" and not str(p.get("source") or "").startswith("manual"):
            excluded_non_direct_points.append({
                "id": p.get("id", ""),
                "name": p.get("name", ""),
                "url": url,
                "reason": str(c.get("reason") or "non_direct"),
            })
            continue

        # Keep links that redirect to social media (including legacy cache entries before v1.6)
        if st == "social_redirect" or _is_legacy_social_redirect(c):
            ext = c.get("extracted") or {}
            if ext:
                changed, added_cnt = apply_enrichment_to_point(p, ext, replace_site_data=False)
                newly_added_products += added_cnt
                if changed:
                    enriched_points_count += 1
            kept_points.append(p)
            continue

        # Association / multi-farm directory URL (e.g. hmlry.fi): hide wrong link, strip stale site tags, keep the farm point
        if st == "directory":
            directory_site_points.append({"id": p.get("id", ""), "name": p.get("name", ""), "url": url})
            contacts["website"] = None
            p["contacts"] = contacts
            strip_site_enrichment_from_point(p)
            recompute_data_quality(p)
            kept_points.append(p)
            continue

        # Site under construction ("im Aufbau" / "coming soon"): keep if manual or has product descriptions; log for review
        if st == "under_construction":
            is_manual_pt = str(p.get("source") or "").startswith("manual")
            has_prods_desc = _point_has_non_site_products(p)
            under_construction_site_points.append({"id": p.get("id", ""), "name": p.get("name", ""), "url": url})
            if is_manual_pt or has_prods_desc:
                contacts["website"] = None
                p["contacts"] = contacts
                strip_site_enrichment_from_point(p)
                recompute_data_quality(p)
                if not is_manual_pt:
                    review_broken_with_products.append({
                        "id": p.get("id", ""),
                        "name": p.get("name", ""),
                        "country": p.get("country", ""),
                        "url": url,
                        "status": st,
                        "reason": str(c.get("reason") or "under_construction"),
                        "category": "under_construction",
                        "products_l2": list(p.get("products_l2") or []),
                    })
                kept_points.append(p)
            else:
                dead_site_points.append({"id": p.get("id", ""), "name": p.get("name", ""), "url": url})
            continue

        # Parked / Namecheap / Wix placeholder / gambling hijack:
        # - Without product descriptions (non-manual): drop point completely
        # - With product descriptions (non-manual): keep point, hide broken link, and log to review_broken_with_products
        if st == "parked":
            is_manual_pt = str(p.get("source") or "").startswith("manual")
            has_prods_desc = _point_has_non_site_products(p)
            p_reason = str(c.get("reason") or "parked")
            dead_site_points.append({"id": p.get("id", ""), "name": p.get("name", ""), "url": url})
            if is_manual_pt or has_prods_desc:
                contacts["website"] = None
                p["contacts"] = contacts
                strip_site_enrichment_from_point(p)
                recompute_data_quality(p)
                if not is_manual_pt:
                    rev_cat = "recently_registered" if p_reason == "recently_registered" else "parked_or_abandoned"
                    review_broken_with_products.append({
                        "id": p.get("id", ""),
                        "name": p.get("name", ""),
                        "country": p.get("country", ""),
                        "url": url,
                        "status": st,
                        "reason": p_reason,
                        "category": rev_cat,
                        "products_l2": list(p.get("products_l2") or []),
                    })
                kept_points.append(p)
            continue

        # True SSRF (internal IP / forbidden port / scheme): hide immediately & strip stale site tags
        if st == "blocked_ssrf":
            ssl_site_points.append({"id": p.get("id", ""), "name": p.get("name", ""), "url": url})
            contacts["website"] = None
            p["contacts"] = contacts
            strip_site_enrichment_from_point(p)
            recompute_data_quality(p)
            kept_points.append(p)
            continue

        # Dead / soft-404 / broken SSL: hide & strip stale site tags once confirmed
        if st in ("dead", "ssl_error"):
            fc = _entry_fail_count(c)
            if fc >= HIDE_LINK_FAIL_THRESHOLD:
                is_manual_pt = str(p.get("source") or "").startswith("manual")
                has_prods_desc = _point_has_non_site_products(p)
                if st == "dead":
                    dead_site_points.append({"id": p.get("id", ""), "name": p.get("name", ""), "url": url})
                    if not is_manual_pt and not has_prods_desc:
                        continue
                else:
                    ssl_site_points.append({"id": p.get("id", ""), "name": p.get("name", ""), "url": url})
                contacts["website"] = None
                p["contacts"] = contacts
                strip_site_enrichment_from_point(p)
                recompute_data_quality(p)
                if st == "dead" and not is_manual_pt and has_prods_desc:
                    review_broken_with_products.append({
                        "id": p.get("id", ""),
                        "name": p.get("name", ""),
                        "country": p.get("country", ""),
                        "url": url,
                        "status": st,
                        "reason": str(c.get("reason") or "dead"),
                        "category": "dead_or_abandoned",
                        "products_l2": list(p.get("products_l2") or []),
                    })
                kept_points.append(p)
                continue
            pending_recheck_points += 1
            ext = c.get("extracted") or {}
            if ext:
                changed, added_cnt = apply_enrichment_to_point(p, ext, replace_site_data=False)
                newly_added_products += added_cnt
                if changed:
                    enriched_points_count += 1
            kept_points.append(p)
            continue

        # Transient error: preserve link on 1-2 glitches, hide broken link after ERROR_HIDE_THRESHOLD consecutive errors
        if st == "error":
            err_cnt = int(c.get("error_count") or 1)
            if err_cnt >= ERROR_HIDE_THRESHOLD:
                dead_site_points.append({"id": p.get("id", ""), "name": p.get("name", ""), "url": url})
                contacts["website"] = None
                p["contacts"] = contacts
                strip_site_enrichment_from_point(p)
                recompute_data_quality(p)
                if not str(p.get("source") or "").startswith("manual") and _point_has_non_site_products(p):
                    review_broken_with_products.append({
                        "id": p.get("id", ""),
                        "name": p.get("name", ""),
                        "country": p.get("country", ""),
                        "url": url,
                        "status": st,
                        "reason": str(c.get("error") or "chronic_error")[:120],
                        "category": "dead_or_abandoned",
                        "products_l2": list(p.get("products_l2") or []),
                    })
                kept_points.append(p)
                continue
            ext = c.get("extracted") or {}
            if ext:
                changed, added_cnt = apply_enrichment_to_point(p, ext, replace_site_data=False)
                newly_added_products += added_cnt
                if changed:
                    enriched_points_count += 1
            kept_points.append(p)
            continue

        if st == "ok":
            ext = c.get("extracted") or {}
            changed, added_cnt = apply_enrichment_to_point(p, ext, replace_site_data=True, ref_now=ref_now)
            newly_added_products += added_cnt
            if changed:
                enriched_points_count += 1
            if filter_url and url in url_candidates:
                pid_key = str(p.get("id") or url)
                print(f"\n--- DIAGNOSTIC [--url {filter_url}] {p.get('name')} ({pid_key}) ---", flush=True)
                print(f"  URL: {url} | HTTP={c.get('http_code')} | browser_ua={bool(c.get('browser_ua_fallback'))} | osm_timestamp={p.get('osm_timestamp')} (stale={is_osm_point_stale(p, ref_now)}) | subpages={c.get('subpages') or ([c['subpage']] if c.get('subpage') else [])}", flush=True)
                if c.get("_diag_snippet"):
                    print(f"  SNIPPET: {c.get('_diag_snippet')}", flush=True)
                if c.get("_diag_subpages"):
                    print("  SUBPAGES_DEBUG:", flush=True)
                    for sp_line in c["_diag_subpages"]:
                        print(f"    - {sp_line}", flush=True)
                if c.get("_diag_product_debug"):
                    print("  PRODUCTS_DEBUG:", flush=True)
                    for pk, pval in c["_diag_product_debug"].items():
                        print(f"    - {pk}: {pval}", flush=True)
                if pid_key in url_target_before:
                    b = url_target_before[pid_key]
                    print(f"  BEFORE products_l2={b['products_l2']} (from_site={b['products_from_site']})", flush=True)
                    print(f"  BEFORE phone={b['phone']} | addr={b['address']} | payments={b['payments']}", flush=True)
                print(f"  AFTER  products_confirmed={p.get('products_confirmed')}", flush=True)
                print(f"  AFTER  products_inferred={p.get('products_inferred')}", flush=True)
                print(f"  AFTER  products_from_site={p.get('products_from_site')}", flush=True)
                print(f"  AFTER  products_l2={p.get('products_l2')}", flush=True)
                print(f"  AFTER  hours={p.get('hours')}", flush=True)
                print(f"  AFTER  preorder_schedule={p.get('preorder_schedule')}", flush=True)
                print(f"  AFTER  delivery_areas={p.get('delivery_areas')} | delivery_fee={p.get('delivery_fee')}", flush=True)
                print(f"  AFTER  order_methods={p.get('order_methods')}", flush=True)
                print(f"  AFTER  payments={p.get('payments')} | site_payments_checked={p.get('site_payments_checked')}", flush=True)
                print(f"  AFTER  phone={(p.get('contacts') or {}).get('phone')} | addr={(p.get('address') or {}).get('formatted')} | directions_hint={p.get('directions_hint')}", flush=True)
                print(f"  AFTER  amenities={p.get('amenities')} | takeaway_uncertain={p.get('takeaway_uncertain')}", flush=True)
                print(f"  AFTER  data_quality={p.get('data_quality')}", flush=True)
        kept_points.append(p)

    if args.dry_run:
        if filter_url and not url_candidates:
            print(f"[!] По фильтру --url '{filter_url}' ни одной карточки с таким сайтом не найдено.", flush=True)
        print(
            f"[dry-run] Обогащено карточек: {enriched_points_count} (+{newly_added_products} тегов продуктов). "
            f"Исключено не прямых: {len(excluded_non_direct_points)}. "
            f"Скрыто ссылок: мёртвых/парковка/казино={len(dead_site_points)}, каталоги={len(directory_site_points)}, SSL/SSRF={len(ssl_site_points)}.",
            flush=True,
        )
        return

    # Post-enrichment hygiene: drop non-manual incomplete cards (0 products without contact+hours, OR <=10% inferred-only stubs)
    final_kept_points: list[dict[str, Any]] = []
    dropped_empty_stubs = 0
    dropped_inferred_only = 0
    for p in kept_points:
        is_manual = str(p.get("source") or "").startswith("manual")
        has_prods = bool(p.get("products_l2") or p.get("products_l1"))
        site_u = (p.get("contacts") or {}).get("website")
        has_live_site = bool(site_u and not is_social_or_messenger_url(site_u))
        dq = p.get("data_quality") or {}
        if not is_manual and not p.get("is_24_7") and not has_live_site:
            if not has_prods and (not dq.get("has_contact") or not dq.get("has_hours")):
                dropped_empty_stubs += 1
                continue
            if (
                not dq.get("has_address")
                and not dq.get("has_hours")
                and not dq.get("has_contact")
                and not dq.get("has_confirmed_products")
            ):
                dropped_inferred_only += 1
                continue
        final_kept_points.append(p)
    if dropped_empty_stubs or dropped_inferred_only:
        print(
            f"  Отсеяно неполных карточек: без товаров={dropped_empty_stubs}, 10% только по названию={dropped_inferred_only}",
            flush=True,
        )
    kept_points = final_kept_points

    # Populate localized notes_i18n from persistent cache (and DeepL Free API when DEEPL_API_KEY is configured)
    deepl_key = os.environ.get("DEEPL_API_KEY", "").strip()
    raw_t_langs = (args.translate_langs or os.environ.get("DEEPL_TARGET_LANGS", "")).strip().lower()
    if raw_t_langs == "all":
        t_langs = list(DEEPL_LANG_MAP.keys())
    elif raw_t_langs:
        t_langs = [x.strip() for x in re.split(r"[,\s;]+", raw_t_langs) if x.strip()]
    else:
        t_langs = list(DEFAULT_TRANSLATE_LANGS)
    translated_notes_pts, newly_translated_notes = translate_points_notes_with_cache(
        kept_points,
        target_langs=t_langs,
        api_key=deepl_key,
        char_budget=args.translate_char_budget,
        dry_run=args.dry_run,
    )
    if translated_notes_pts:
        print(
            f"  Локализовано описаний «О точке» (notes_i18n): {translated_notes_pts} карточек (новых переводов: {newly_translated_notes})",
            flush=True,
        )

    # Save only changed per-country shards (data/countries/<cc>.json) to keep I/O and git diffs minimal
    by_country: dict[str, list[dict[str, Any]]] = {}
    for p in kept_points:
        cc = str(p.get("country") or "").upper()
        if cc:
            by_country.setdefault(cc, []).append(p)
    written_shards = 0
    if by_country:
        COUNTRIES_DIR.mkdir(parents=True, exist_ok=True)
        for cc, c_pts in by_country.items():
            new_snap = json.dumps(c_pts, ensure_ascii=False, separators=(",", ":"))
            if orig_country_snapshots.get(cc) == new_snap:
                continue
            save_json(
                COUNTRIES_DIR / f"{cc.lower()}.json",
                {
                    "updated_at": country_updated_at.get(cc) or updated_at_val or utc_now_iso(),
                    "country": cc,
                    "count": len(c_pts),
                    "points": c_pts,
                },
                compact=True,
            )
            written_shards += 1

        index_file = DATA_DIR / "index.json"
        if written_shards > 0 and index_file.exists():
            try:
                idx_data = json.loads(index_file.read_text(encoding="utf-8"))
                if isinstance(idx_data, dict) and isinstance(idx_data.get("countries"), list):
                    for c_entry in idx_data["countries"]:
                        c_code = str(c_entry.get("code") or "").upper()
                        if c_code in by_country:
                            c_entry["count"] = len(by_country[c_code])
                    reg_counts: dict[str, int] = {}
                    for pt in kept_points:
                        rid = str(pt.get("region_id") or "")
                        if rid:
                            reg_counts[rid] = reg_counts.get(rid, 0) + 1
                    if isinstance(idx_data.get("regions"), list):
                        for r_entry in idx_data["regions"]:
                            rid = str(r_entry.get("id") or "")
                            if rid in reg_counts:
                                r_entry["active"] = reg_counts[rid]
                    idx_data["total_unique_points"] = sum(int(c.get("count") or 0) for c in idx_data["countries"])
                    idx_data["updated_at"] = utc_now_iso()
                    save_json(index_file, idx_data, compact=False)
            except Exception as exc:
                print(f"  [!] Не удалось синхронизировать index.json: {exc}", flush=True)

    if filter_url:
        total_elapsed = time.monotonic() - run_started
        if not url_candidates:
            print(f"[!] По фильтру --url '{filter_url}' ни одной карточки с таким сайтом не найдено.", flush=True)
        print(
            f"Точечная проверка --url завершена за {total_elapsed:.1f}с! "
            f"Обновлено шардов стран: {written_shards}/{len(by_country)}.",
            flush=True,
        )
        return

    review_by_cat: dict[str, int] = {}
    for item in review_broken_with_products:
        cat = str(item.get("category") or "other")
        review_by_cat[cat] = review_by_cat.get(cat, 0) + 1

    report_data = {
        "updated_at": utc_now_iso(),
        "queue_total": total_queue,
        "queue_remaining": remaining_queue,
        "checked_this_run": checked_now,
        "ok_this_run": ok_now,
        "social_redirect_this_run": social_now,
        "directory_this_run": directory_now,
        "non_direct_this_run": non_direct_now,
        "under_construction_this_run": under_construction_now,
        "parked_this_run": parked_now,
        "dead_this_run": dead_now,
        "ssl_error_this_run": ssl_now,
        "blocked_ssrf_this_run": blocked_now,
        "error_this_run": error_now,
        "total_cached_sites": len(cache),
        "enriched_points": enriched_points_count,
        "added_product_tags": newly_added_products,
        "translated_notes_points": translated_notes_pts,
        "newly_translated_notes": newly_translated_notes,
        "excluded_non_direct_total": len(excluded_non_direct_points),
        "under_construction_sites_total": len(under_construction_site_points),
        "directory_sites_total": len(directory_site_points),
        "dead_sites_total": len(dead_site_points),
        "ssl_sites_total": len(ssl_site_points),
        "pending_recheck_total": pending_recheck_points,
        "review_broken_with_products_total": len(review_broken_with_products),
        "review_broken_with_products_by_category": review_by_cat,
        "review_broken_with_products": review_broken_with_products[:250],
        "excluded_non_direct_sample": excluded_non_direct_points[:20],
        "directory_sites_sample": directory_site_points[:20],
        "dead_sites_sample": dead_site_points[:20],
        "ssl_sites_sample": ssl_site_points[:20],
    }
    save_json(ENRICH_REPORT_FILE, report_data)

    rep = REPORT_FILE.read_text(encoding="utf-8") if REPORT_FILE.exists() else "# RootFaro Data Report\n"
    marker = "\n## Бот-обогатитель сайтов"
    if marker in rep:
        rep = rep.split(marker)[0]
    extra = [
        "",
        "## Бот-обогатитель сайтов",
        (
            f"- **Проверено сайтов за запуск:** {checked_now} из {total_queue} в очереди "
            f"(живых: {ok_now}, соцсети: {social_now}, каталоги: {directory_now}, не прямые: {non_direct_now}, "
            f"в разработке: {under_construction_now}, парковка/казино: {parked_now}, мёртвых: {dead_now}, битый SSL: {ssl_now}, "
            f"SSRF-блок: {blocked_now}, временные ошибки: {error_now})"
        ),
        f"- **Всего в кэше бота:** {len(cache)} сайтов",
        f"- **Дополнено карточек данными с сайтов:** **{enriched_points_count}** (+{newly_added_products} тегов продуктов)",
        f"- **Переведено описаний «О точке» (DeepL / кэш):** {translated_notes_pts} карточек (новых переводов: {newly_translated_notes})",
        f"- **Отсеяно не прямых продаж (агрегаторы / B2B / дистрибуция):** {len(excluded_non_direct_points)}",
        f"- **Скрыто проблемных ссылок (мёртвых/парковка/казино / в разработке / каталоги / битый SSL):** {len(dead_site_points)} / {len(under_construction_site_points)} / {len(directory_site_points)} / {len(ssl_site_points)}",
        f"- **На разбор (есть описание товаров, но сайт битый/в разработке):** {len(review_broken_with_products)} ({review_by_cat or 'нет'})",
    ]
    atomic_write_text(REPORT_FILE, rep.rstrip() + "\n" + "\n".join(extra) + "\n")

    total_elapsed = time.monotonic() - run_started
    print(
        f"Готово за {total_elapsed:.1f}с! Обогащено карточек: {enriched_points_count} (+{newly_added_products} тегов продуктов). "
        f"Обновлено шардов стран: {written_shards}/{len(by_country)}. "
        f"Отсеяно не прямых: {len(excluded_non_direct_points)}. "
        f"Скрыто ссылок: мёртвых/парковка/казино={len(dead_site_points)}, каталоги={len(directory_site_points)}, SSL/SSRF={len(ssl_site_points)}.",
        flush=True,
    )

if __name__ == "__main__":
    main()
