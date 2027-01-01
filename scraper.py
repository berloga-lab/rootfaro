#!/usr/bin/env python3
"""
RootFaro OSM Data Scraper & Quality Pipeline (v3.18 — IPv4 Error Preservation, Geofabrik Circuit Breaker & Overpass Cooldown Wait)
- Fast inline country-bounded Overpass queries (area.c + bbox, without slow farmyard/building polygon scans)
- Smart mirror failover: 1 attempt per mirror (no 429 retry loops), dead-mirror cooldown, last-working mirror priority
- Strict European ISO country validation (prevents silent cross-border leakage)
- Accurate 24/7 detection (distinguishes confirmed 24/7 vs daytime vending machines)
- Pan-European product extraction without cross-language false positives (fixes Nordic `med`->honey & IT/RO `voi`->butter)
- Multi-lingual organic, pick-your-own (SJÄLVPLOCK/itsepoiminta), "by appointment" hours, and European payment tags
- Early quarantine for non-direct/B2B/wholesale-only/private OSM entries & stripping of association directory URLs
- Clean European address formatting (no bare-postcode-only formatted addresses, Italian `snc`, postcode normalization)
- Soft hospitality check: flags brewpubs/Brauhaus for takeaway check, quarantines those with no contacts
- Spatial-hash O(N) deduplication & careful manual merge (stable MD5 IDs, non-empty updates)
- High-speed Geofabrik pipeline: background next-PBF prefetch (with disk-space guard) + streaming `osmium export` via stdout
- Partial-run safe sharding: untouched countries keep their enriched data/countries/<cc>.json shards intact
- Sharded per-country JSON output (data/countries/<cc>.json) + --dry-run / --max-regions / --no-prefetch CLI flags
"""

from __future__ import annotations

import argparse
import calendar
import concurrent.futures
import errno
import hashlib
import http.client
import json
import math
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter, defaultdict
from datetime import date as _date
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable

ROOT_DIR = Path(__file__).resolve().parent
REGIONS_FILE = ROOT_DIR / "regions.json"
DATA_DIR = ROOT_DIR / "data"
AUTO_DIR = DATA_DIR / "auto"
MERGED_DIR = DATA_DIR / "merged"
QUARANTINE_DIR = DATA_DIR / "quarantine"
COUNTRIES_DIR = DATA_DIR / "countries"
MANUAL_POINTS_FILE = DATA_DIR / "manual" / "points.json"
MANUAL_EXCLUDE_FILE = DATA_DIR / "manual" / "exclude.json"
UA_EXCLUDED_ZONES_FILE = DATA_DIR / "excluded_zones_ua.geojson"
ALL_POINTS_FILE = DATA_DIR / "all_points.json"
INDEX_FILE = DATA_DIR / "index.json"
REPORT_FILE = ROOT_DIR / "REPORT.md"

OVERPASS_MIRRORS = [
    "https://overpass-api.de/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
    "https://maps.mail.ru/osm/tools/overpass/api/interpreter",
    "https://overpass.private.coffee/api/interpreter",
]

USER_AGENT = "RootFaro-Scraper/3.18 (+https://github.com/berloga-lab/rootfaro)"
OVERPASS_QUERY_TIMEOUT = 35
HTTP_TIMEOUT = 45
REGION_DEADLINE_SEC = 90
PREFETCH_MIN_FREE_BYTES = 6 * 1024 * 1024 * 1024  # Require >=6 GB free disk before prefetching next PBF
DEAD_MIRROR_COOLDOWN_SEC = 300
OVERPASS_RATE_LIMIT_COOLDOWN_SEC = 65
OVERPASS_TIMEOUT_COOLDOWN_SEC = 60
OVERPASS_MAX_COOLDOWN_WAIT_SEC = 70
OVERPASS_INTER_REGION_DELAY_SEC = 4.5
GEOFABRIK_CIRCUIT_BREAKER_THRESHOLD = 2

_IPV6_UNREACHABLE = False


def _create_connection_ipv4_first(
    address: tuple[str, int],
    timeout: Any = socket._GLOBAL_DEFAULT_TIMEOUT,
    source_address: tuple[str, int] | None = None,
) -> socket.socket:
    """Connect trying IPv4 (AF_INET) first, skipping unreachable IPv6 and preserving real IPv4 errors."""
    global _IPV6_UNREACHABLE
    host, port = address
    infos = socket.getaddrinfo(host, port, 0, socket.SOCK_STREAM)
    ipv4_infos = [item for item in infos if item[0] == socket.AF_INET]
    other_infos = [item for item in infos if item[0] != socket.AF_INET]
    ordered_infos = ipv4_infos if (_IPV6_UNREACHABLE and ipv4_infos) else (ipv4_infos + other_infos)

    ipv4_err: OSError | None = None
    last_err: OSError | None = None
    for af, socktype, proto, _, sa in ordered_infos:
        if _IPV6_UNREACHABLE and af == socket.AF_INET6 and ipv4_infos:
            continue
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
            if af == socket.AF_INET:
                ipv4_err = exc
            elif af == socket.AF_INET6 and exc.errno in (
                errno.ENETUNREACH,
                errno.EHOSTUNREACH,
                errno.EADDRNOTAVAIL,
            ):
                _IPV6_UNREACHABLE = True
            if sock is not None:
                sock.close()
    if ipv4_err is not None:
        raise ipv4_err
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


_HTTP_OPENER = urllib.request.build_opener(_IPv4FirstHTTPHandler(), _IPv4FirstHTTPSHandler())

# Runtime mirror health tracking (shared across regions in a single run)
_MIRROR_COOLDOWN_UNTIL: dict[str, float] = {}
_PREFERRED_MIRROR: str | None = None

# Country code aliases -> ISO 3166-1 alpha-2
COUNTRY_ALIASES = {
    "UK": "GB",
    "EL": "GR",
}

# Full European ISO 3166-1 alpha-2 coverage for Overpass area filtering
VALID_ISO_COUNTRIES = {
    "AD", "AL", "AT", "BA", "BE", "BG", "BY", "CH", "CY", "CZ",
    "DE", "DK", "EE", "ES", "FI", "FR", "GB", "GR", "HR", "HU",
    "IE", "IS", "IT", "LI", "LT", "LU", "LV", "MC", "MD", "ME",
    "MK", "MT", "NL", "NO", "PL", "PT", "RO", "RS", "SE", "SI",
    "SK", "SM", "UA", "VA", "XK",
}

# Known non-farm directory / parking domains to strip from OSM website tags (keeping the farm card itself)
STRIP_WEBSITE_DOMAINS = (
    "business.site",
    "hmlry.fi",
    "profiles.eco",
    "go.eco",
    "sedo.com",
    "sedoparking.com",
    "dan.com",
    "afternic.com",
    "hugedomains.com",
    "bodis.com",
    "parkingcrew.net",
    # Vending machine manufacturers/suppliers often mistakenly tagged as website= on OSM vending nodes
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

# Social networks & messaging channels: kept clickable if present, but not treated as verified standalone websites
SOCIAL_OR_MESSENGER_DOMAINS = (
    "t.me", "telegram.me", "telegram.dog",
    "facebook.com", "fb.me", "m.facebook.com",
    "instagram.com", "tiktok.com", "youtube.com", "youtu.be",
    "twitter.com", "x.com", "vk.com", "ok.ru",
    "whatsapp.com", "wa.me", "viber.com", "linktr.ee",
)


def is_social_or_messenger_url(url: str | None) -> bool:
    if not url:
        return False
    try:
        host = (urllib.parse.urlparse(url).hostname or "").lower().rstrip(".")
    except Exception:
        return False
    if not host:
        return False
    return any(host == dom or host.endswith("." + dom) for dom in SOCIAL_OR_MESSENGER_DOMAINS)

# Substring stopwords (retail chains, non-food agricultural supply stores, fuel, fastfood)
CHAIN_STOPWORDS = [
    "rewe", "edeka", "aldi", "lidl", "netto", "penny", "kaufland", "marktkauf",
    "real,-", "hit markt", "globus", "dm-drogerie", "rossmann", "müller drogerie", "drogerie müller",
    "albert heijn", "jumbo", "dirk van den broek", "hoogvliet",
    "plus supermarkt", "coop supermarkt", "dekamarkt", "vomar", "ekoplaza",
    "trinkgut", "getränke hoffmann", "dursty", "getränkemarkt", "getränkeland",
    "flaschenpost", "großhandel", "grosshandel", "metro cash", "selgros",
    "aral", "shell", "esso", "totalenergies", "jet tankstelle", "star tankstelle",
    "bft tankstelle", "avd tankstelle", "tankshop",
    "selecta", "späti", "trinkhalle", "tabak", "shisha", "vape",
    "cannabis", "snackautomat", "süßigkeitenautomat", "zigaretten",
    "burger king", "mcdonald", "subway", "starbucks", "backwerk", "kamps bäckerei", "kamps backstube", "kamps filiale", "kamps-filiale",
    "famila", "combi-markt", "markant markt",
    "carrefour", "auchan", "e.leclerc", "intermarché", "intermarche", "monoprix", "franprix", "super u", "hyper u",
    "esselunga", "eurospin", "conad", "pam local", "despar", "coop italia",
    "biedronka", "żabka", "zabka", "stokrotka", "lewiatan", "polo market",
    "tesco", "billa", "penny market", "albert hypermarket", "albert supermarket", "coop jednota",
    "delhaize", "colruyt", "mercadona", "dia supermercado", "eroski", "consum", "alcampo",
    "pingo doce", "continente", "minipreço", "minipreco",
    "sainsbury", "asda", "morrisons", "waitrose", "marks & spencer", "iceland foods", "co-op food", "dunnes stores", "supervalu",
    "rema 1000", "føtex", "fotex", "bilka", "meny", "fakta", "kvickly", "superbrugsen",
    "ica supermarket", "ica maxi", "ica nära", "willys", "hemköp", "hemkop", "city gross",
    "kiwi minipris", "bunnpris", "joker butikk", "k-market", "k-supermarket", "k-citymarket", "s-market", "prisma",
    "konzum", "plodine", "studenac", "tommy market", "mercator", "mega image", "profi market", "profi super",
    "fantastico", "rimi hyper", "rimi mini", "rimi super", "maxima ", "selver", "norfa", "sklavenitis", "vassilopoulos",
    "атб-маркет", "сільпо", "сильпо", "фора", "varus", "варус", "novus", "новус", "ашан", "linella", "krónan",
    # Non-food supply / equipment stores (e.g. beekeeping equipment, animal feed, garden centers)
    "imkereibedarf", "bienenbedarf", "imkerbedarf", "landhandel", "futterhandel",
    "інвентар для бджолярів", "товари для бджолярів", "інвентар для пасіки", "бджолоінвентар",
    "инвентарь для пчеловодов", "товары для пчеловодов", "пчелоинвентарь", "все для пасіки", "всё для пасеки",
    "beekeeping supplies", "beekeeping equipment", "sprzęt pszczelarski", "včelařské potřeby", "včelárske potreby",
    "matériel d'apiculture", "echipament apicol", "attrezzature apicoltura", "méhészeti eszközök", "imkerartikelen", "bijenteeltbenodigdheden",
    "gartencenter", "tierbedarf", "reitsport", "baumarkt", "raiffeisen-markt", "raiffeisenmarkt",
    # Pan-European agrochemistry, fertilizers, plant protection, farm machinery & B2B/industrial suppliers
    "нафтохім", "нефтехим", "агрохім", "агрохим", "мінеральні добрива", "минеральные удобрения",
    "засоби захисту рослин", "средства защиты растений", "сільгосптехніка", "сельхозтехника",
    "комбікорм", "комбикорм", "зоомагазин", "ветпрепарат", "садовий центр", "садовый центр",
    "оптовий склад", "оптовый склад", "пивоварний завод", "пивоваренный завод", "пивзавод", "пивкомбінат", "пивкомбинат", "спиртзавод",
    "оболонь", "obolon", "зіберт", "зиберт", "zibert", "beermaster", "чернігівське", "черниговское", "славутич", "carlsberg", "heineken", "ab inbev",
    "молзавод", "молокозавод", "м'ясокомбінат", "мясокомбинат", "сирзавод", "сырзавод", "маслозавод", "консервний завод", "консервный завод", "вінзавод", "винзавод",
    "хлібозавод", "хлебозавод", "хлібокомбінат", "хлебокомбинат", "бердичівський хліб", "бердичевский хлеб",
    "кулиничі", "кулиничи", "київхліб", "киевхлеб", "хлібпром", "хлебпром", "цар хліб", "царь хлеб",
    "großbäckerei", "grossbäckerei", "grossbaeckerei", "broodfabriek", "fabrică de pâine", "fabrica de paine",
    "piekarnia przemysłowa", "průmyslová pekárna", "industrial bakery", "boulangerie industrielle",
    "panificio industriale", "panificadora industrial", "brödfabrik", "brødfabrik",
    "îngrășăminte", "ingrasaminte", "fitosanitar", "utilaje agricole", "depozit en-gros", "fabrică de bere", "fabrica de bere",
    "nawozy mineralne", "środki ochrony roślin", "maszyny rolnicze", "hurtownia",
    "hnojiva", "ochrana rostlin", "zemědělská technika", "velkoobchod", "hnojivá", "veľkoobchod",
    "műtrágya", "növényvédő", "mezőgazdasági gép", "nagykereskedelem",
    "poljoprivredna apoteka", "umjetna gnojiva", "zaštita bilja", "veleprodaja", "kmetijska zadruga",
    "pflanzenschutz", "düngemittel", "landmaschinen", "agrartechnik", "großbrauerei",
    "landbouwmechanisatie", "gewasbescherming", "produits phytosanitaires", "matériel agricole",
    "concimi", "fitofarmaci", "macchine agricole", "fitosanitarios", "fertilizantes", "maquinaria agrícola",
    "växtskydd", "gödsel", "gødning", "lannoitteet", "väetised", "mēslojums", "trąšos", "λιπάσματα", "φυτοφάρμακα",
    "dedeman", "leroy merlin", "obi markt", "hornbach", "bauhaus", "epicentr", "епіцентр",
]

# Compound/stem stopwords intentionally matched inside compound words (e.g. Zigarettenautomat, Biogas-Großhandel, Агрохімсервіс)
_CHAIN_SUBSTRING_STEMS = {
    "tankshop", "getränkemarkt", "getränkeland", "großhandel", "grosshandel",
    "snackautomat", "süßigkeitenautomat", "zigaretten", "mcdonald",
    "imkereibedarf", "bienenbedarf", "imkerbedarf", "landhandel", "futterhandel",
    "бджолоінвентар", "пчелоинвентарь", "imkerartikelen", "bijenteeltbenodigdheden",
    "gartencenter", "tierbedarf", "reitsport", "baumarkt", "raiffeisenmarkt",
    "нафтохім", "нефтехим", "агрохім", "агрохим", "сільгосптехніка", "сельхозтехника",
    "комбікорм", "комбикорм", "зоомагазин", "ветпрепарат",
    "пивзавод", "пивкомбінат", "пивкомбинат", "спиртзавод",
    "молзавод", "молокозавод", "м'ясокомбінат", "мясокомбинат", "сирзавод", "сырзавод",
    "маслозавод", "вінзавод", "винзавод", "хлібозавод", "хлебозавод", "хлібокомбінат", "хлебокомбинат",
    "großbäckerei", "grossbäckerei", "grossbaeckerei", "broodfabriek", "brödfabrik", "brødfabrik",
    "großbrauerei", "pflanzenschutz", "düngemittel", "landmaschinen", "agrartechnik",
    "landbouwmechanisatie", "gewasbescherming", "velkoobchod", "veľkoobchod", "nagykereskedelem",
    "veleprodaja", "hurtownia",
}

_CHAIN_SUBSTRING_STOPWORDS: tuple[str, ...] = tuple(
    sw for sw in CHAIN_STOPWORDS
    if (" " in sw.strip() or "-" in sw.strip() or "," in sw.strip() or sw.strip().lower() in _CHAIN_SUBSTRING_STEMS)
)
_CHAIN_BOUNDED_STOPWORDS: tuple[str, ...] = tuple(
    sorted(
        {
            "spar", "kiosk", "cbd",
            *(
                sw.strip().lower()
                for sw in CHAIN_STOPWORDS
                if sw.strip()
                and " " not in sw.strip()
                and "-" not in sw.strip()
                and "," not in sw.strip()
                and sw.strip().lower() not in _CHAIN_SUBSTRING_STEMS
            ),
        },
        key=len,
        reverse=True,
    )
)

# Boundary-safe brand/short stopwords (e.g. "aldi" must NOT match "Waldidyll"/"Baldinger";
# "aral" must NOT match "Harald"; "esso" must NOT match "Essoyes"/"Bessonerie"; "spar" != "Spargel")
CHAIN_WORD_STOPWORDS_RE = re.compile(
    r"(?<![^\W\d_])(?:" + "|".join(re.escape(w) for w in _CHAIN_BOUNDED_STOPWORDS) + r")(?![^\W\d_])",
    re.I,
)

# Generic corner/grocery stores mistakenly tagged as shop=farm in OSM (without farm_shop=yes or produce)
GENERIC_GROCERY_NAME_RE = re.compile(
    r"^\s*(?:"
    r"продуктов(?:ий|ый)\s+магазин|продовольч(?:ий|ий\s+товари)|продовольственный\s+магазин|"
    r"магазин\s+продукт(?:ів|ов)|продукт(?:и|ы)(?:\s+харчування|\s+питания)?|"
    r"гастроном|міні[\-\s]?маркет|мини[\-\s]?маркет|крамниця\s+продуктів|"
    r"magazin\s+alimentar|alimentara|magazin\s+de\s+produse\s+alimentare|"
    r"sklep\s+spożywczy|potraviny|večerka|élelmiszerbolt|lebensmittelgeschäft|"
    r"grocery\s+store|convenience\s+store|mini[\-\s]?market"
    r")(?:\s*№?\s*\d+)?\s*$",
    re.I,
)

# Non-agricultural vending values to reject
BAD_VENDING_TOKENS = {
    "cigarettes", "tobacco", "condoms", "parking_tickets", "public_transport_tickets",
    "tickets", "excrement_bags", "fuel", "stamps", "newspapers", "parcel_pickup",
    "parcel_mail_in", "bicycle_tube", "electronics", "sim_cards", "vapes",
    "e-cigarettes", "cannabis", "cbd", "toys", "chewing_gum", "coffee",
    "sweets", "snacks", "candy", "sex_toys", "medicine", "first_aid",
    "fishing_bait", "animal_food", "dog_food", "water", "bottle_return",
}

# Agricultural vending values we accept
GOOD_VENDING_TOKENS = {
    "food", "milk", "raw_milk", "eggs", "cheese", "meat", "sausages", "bbq",
    "potatoes", "vegetables", "fruit", "apples", "strawberries", "berries",
    "asparagus", "honey", "bread", "bakery", "ice_cream", "dairy", "butter",
    "yogurt", "jam", "pasta", "farm", "farm_products", "regional_products",
    "juice", "apple_juice", "wine", "cider", "oil", "flour", "pumpkins", "fish",
}

# Disused / abandoned OSM prefixes
DISUSED_PREFIXES = (
    "disused:", "abandoned:", "was:", "demolished:", "removed:", "razed:",
)

# Product keyword mapping -> (L1, L2) (also imported by enricher.py)
# NOTE: Avoid bare cross-language homographs like "med" (DA/SV/NO "with") and "voi" (IT/RO "you/will")
PRODUCT_RULES: list[tuple[list[str], str, str]] = [
    # Dairy & Eggs
    (["rohmilch", "raw_milk", "raw milk", "rauwe melk", "lait cru", "milchtankstelle", "melktap", "latte crudo", "surowe mleko", "syrové mléko", "surové mlieko", "leche cruda", "leite cru", "råmælk", "råmjölk", "raakamaito", "nyers tej", "sirovo mlijeko", "surovo mleko", "lapte crud", "сире молоко", "сырое молоко"], "dairy_eggs", "raw_milk"),
    (["milch", "milk", "melk", "lait", "laiterie", "milchautomat", "latteria", "mleko", "mlekomat", "mléko", "mlékomat", "mlieko", "mliekomat", "leche", "mælk", "mjölk", "maito", "tejautomata", "mlijeko", "mljekomat", "lapte", "piim", "piens", "pienas", "молоко", "молокомат", "мляко"], "dairy_eggs", "milk"),
    (["eier", "egg", "eggs", "eieren", "oeuf", "oeufs", "œuf", "œufs", "eierautomat", "eierhütte", "eierhof", "uova", "jajka", "jajkomat", "vejce", "vajíčka", "vajcia", "huevos", "ovos", "æg", "ägg", "gårdsägg", "kananmunat", "kananmunia", "tojás", "jajca", "ouă", "munad", "lauku olas", "vistu olas", "kiaušiniai", "яйця", "яйца", "αυγά"], "dairy_eggs", "eggs"),
    (["käse", "kaese", "cheese", "kaas", "fromage", "fromages", "fromagerie", "käserei", "kaasmakerij", "boerenkaas", "formaggio", "formaggi", "caseificio", "sery", "serowarnia", "sýr", "sýry", "sýrárna", "syr", "syry", "syráreň", "queso", "quesería", "queijo", "queijaria", "gårdsost", "getost", "ostbutik", "ostbod", "gårdsmejeri", "juusto", "juustola", "sajtműhely", "sirana", "sirarstvo", "brânză", "cașcaval", "juust", "siers", "sūris", "сир", "сироварня", "сыр", "сыроварня", "сирене", "τυρί"], "dairy_eggs", "cheese"),
    (["butter", "boter", "beurre", "burro", "masło", "máslo", "maslo", "mantequilla", "manteiga", "smør", "smör", "kirnuvoi", "tilavoi", "meijerivoi", "luomuvoi", "maslac", "või", "sviests", "sviestas", "вершкове масло", "сливочное масло"], "dairy_eggs", "butter"),
    (["joghurt", "yogurt", "yoghurt", "yaourt", "yaourts", "quark", "kwark", "kefir", "jogurt", "twaróg", "tvaroh", "ricotta", "jugurtti", "skuta", "smântână", "творог", "йогурт", "кисело мляко"], "dairy_eggs", "yogurt"),
    (["bauernhofeis", "hofeis", "boerenijs", "boerderij-ijs", "ice_cream", "ice cream", "eisautomat", "ijsboerderij", "milcheis", "glace fermière", "glaces fermières", "glace artisanale", "crème glacée", "gelato artigianale", "hjemmelavet is", "gård-is", "gårdsis", "isbutik", "isbod", "gårdsglass", "glassbar", "lody rzemieślnicze", "zmrzlina", "домашнее мороженое"], "dairy_eggs", "ice_cream"),
    (["molkerei", "dairy", "zuivel", "milchprodukte", "produits laitiers", "latticini", "nabiał", "mléčné výrobky", "mliečne výrobky", "lácteos", "laticínios", "mejeri", "meieri", "meijeri", "mljekara", "mlekarna", "lactate", "молочні продукти", "молочная продукция"], "dairy_eggs", "dairy_general"),
    # Meat & Poultry
    (["rindfleisch", "rind", "beef", "rundvlees", "boeuf", "bœuf", "viande de boeuf", "viande de bœuf", "viande bovine", "angus", "galloway", "limousin", "highland", "manzo", "carne bovina", "wołowina", "hovězí", "hovädzie", "ternera", "novilho", "oksekød", "nötkött", "storfekjøtt", "naudanliha", "naudanlihaa", "marhahús", "govedina", "яловичина", "говядина"], "meat", "beef"),
    (["schweinefleisch", "schwein", "pork", "varkensvlees", "porc", "viande de porc", "porc fermier", "maiale", "suino", "wieprzowina", "vepřové", "bravčové", "cerdo", "porco", "svinekød", "fläskkött", "sianliha", "sertéshús", "svinjetina", "свинина"], "meat", "pork"),
    (["geflügel", "gefluegel", "hähnchen", "hühner", "pute", "ente", "gans", "poultry", "kip", "pluimvee", "volaille", "volailles", "poulet", "poulets", "canard", "dinde", "oie", "pollame", "pollo", "drób", "drůbež", "hydina", "frango", "fjerkræ", "fågel", "kyckling", "siipikarja", "baromfi", "perad", "perutnina", "птиця", "птица", "курятина", "качка", "утка", "гуска", "гусь", "індик", "індичка", "индейка", "курка", "курица", "кури", "куры", "kaczka", "indyk", "gęś", "kachna", "krůta", "husa", "rață", "curcan", "gâscă"], "meat", "poultry"),
    (["wildfleisch", "wildbret", "hirsch", "reh", "wildschwein", "game meat", "wild game", "venison", "gibier", "chevreuil", "sanglier", "selvaggina", "dziczyzna", "zvěřina", "zverina", "vildtkød", "viltkött", "riista", "vadhús", "divljač", "divjad", "дичина", "дичь"], "meat", "game"),
    (["wurst", "würstchen", "schinken", "speck", "selcher", "geselchtes", "leberkäse", "salami", "mettwurst", "bratwurst", "sausage", "sausages", "worst", "charcuterie", "saucisse", "saucisses", "saucisson", "jambon", "salumi", "salumificio", "prosciutto", "salsiccia", "wędliny", "kiełbasa", "uzeniny", "klobása", "klobásy", "embutidos", "jamón", "enchidos", "chouriço", "presunto", "pølser", "korv", "makkara", "kolbász", "szalámi", "kulen", "pršut", "kobasice", "klobase", "cârnați", "ковбаса", "колбаса", "сало", "луканка"], "meat", "sausages"),
    (["grillfleisch", "grillgut", "grillautomat", "bbq", "steak"], "meat", "bbq_meat"),
    (["fleisch", "meat", "vlees", "viande", "viandes", "metzgerei", "fleischerei", "hofmetzgerei", "slagerij", "boucherie", "macelleria", "carne", "mięso", "maso", "mäso", "řeznictví", "mäsiarstvo", "carnicería", "talho", "slagter", "gårdschark", "kød", "kött", "kjøtt", "liha", "hentes", "mesnica", "măcelărie", "м'ясо", "мясо", "месо"], "meat", "meat_general"),
    (["fisch", "forelle", "forellen", "lachs", "karpfen", "saibling", "zander", "fischerei", "fischzucht", "teichwirtschaft", "flossomat", "geflossenschaft", "verse vis", "gerookte vis", "viswinkel", "viskwekerij", "forellenkwekerij", "kibbeling", "zalm", "paling", "poisson", "poissons", "truite", "truites", "saumon", "pisciculture", "poissonnerie", "fresh fish", "smoked fish", "fish farm", "trout", "salmon", "pesce", "trota", "pescheria", "ryby", "pstrąg", "karp", "pstruh", "kapr", "rybárna", "pescado", "peixe", "fisk", "røgeri", "rökeri", "kalatila", "ribarnica", "ribgogojnica", "păstrăvărie", "păstrăv", "pește", "zivis", "žuvis", "риба", "форель", "рыба"], "meat", "fish"),
    # Produce
    (["kartoffel", "kartoffeln", "potato", "potatoes", "aardappel", "aardappelen", "pommes de terre", "pomme de terre", "patate", "ziemniaki", "brambory", "zemiaky", "patatas", "batatas", "kartofler", "potatis", "poteter", "peruna", "perunat", "ruokaperuna", "burgonya", "krumpli", "krumpir", "krompir", "cartofi", "kartul", "kartupeļi", "bulvės", "картопля", "картофель", "картофи"], "produce", "potatoes"),
    (["spargel", "asparagus", "asperge", "asperges", "asparagi", "szparagi", "chřest", "špargľa", "espárragos", "espargos", "asparges", "sparris", "parsa", "spárga", "šparoge", "šparglji", "спаржа"], "produce", "asparagus"),
    (["erdbeer", "erdbeeren", "strawberry", "strawberries", "aardbei", "aardbeien", "fraise", "fraises", "fragole", "truskawki", "jahody", "fresas", "morangos", "jordbær", "jordgubbar", "mansikka", "mansikat", "mansikkatila", "eper", "jagode", "căpșuni", "maasikad", "zemenes", "braškės", "полуниця", "клубника"], "produce", "strawberries"),
    (["beeren", "blaubeer", "heidelbeer", "himbeer", "brombeer", "johannisbeer", "berries", "bessen", "frambozen", "framboise", "framboises", "myrtille", "myrtilles", "groseille", "mûres", "petits fruits", "frutti di bosco", "mirtilli", "lamponi", "jagody", "maliny", "borówki", "borůvky", "čučoriedky", "arandanos", "arándanos", "frutos vermelhos", "bær", "marjat", "marjatila", "bogyós", "maline", "borovnice", "fructe de pădure", "marjad", "ogas", "uogos", "ягоди", "ягоды", "малина", "лохина"], "produce", "berries"),
    (["apfel", "äpfel", "aepfel", "birne", "birnen", "apple", "apples", "appel", "appels", "peren", "pomme", "pommes", "poire", "poires", "verger", "streuobst", "jabłka", "gruszki", "jablka", "jablká", "hrušky", "manzanas", "maçãs", "æbler", "äpplen", "epler", "omenat", "almalé", "friss alma", "jabuke", "jabolka", "livadă", "mere proaspete", "õunad", "āboli", "obuoliai", "яблука", "яблоки", "груші"], "produce", "apples"),
    (["gemüse", "gemuese", "vegetable", "vegetables", "groente", "groenten", "légume", "légumes", "legume", "legumes", "maraîcher", "maraîchage", "kürbis", "kuerbis", "pompoen", "potiron", "courge", "kohl", "tomaten", "salat", "salade", "zwiebel", "verdura", "verdure", "ortaggi", "warzywa", "zelenina", "verduras", "grøntsager", "grönsaker", "grønnsaker", "ärtor", "ærter", "vihannekset", "herneet", "herneitä", "zöldség", "povrće", "zelenjava", "köögiviljad", "dārzeņi", "daržovės", "овочі", "овощи", "зеленчуци", "λαχανικά"], "produce", "vegetables"),
    (["kräuter", "kraeuter", "küchenkräuter", "gewürzkräuter", "kruiden", "keukenkruiden", "herbs", "fresh herbs", "herbes aromatiques", "fines herbes", "erbe aromatiche", "zioła", "bylinky", "hierbas", "ervas aromáticas", "krydderurter", "örter", "yrtit", "fűszernövény", "začinsko bilje", "zelišča", "зелень", "трави", "травы"], "produce", "herbs"),
    (["pilze", "speisepilze", "champignon", "champignons", "trüffel", "trueffel", "truffe", "truffes", "paddenstoelen", "paddestoelen", "shiitake", "austernpilze", "pfifferlinge", "steinpilze", "mushroom", "mushrooms", "funghi", "tartufo", "tartufi", "grzyby", "pieczarki", "houby", "huby", "hlíva", "setas", "cogumelos", "svampe", "svamp", "sienet", "gomba", "gljive", "gobe", "ciuperci", "seened", "sēnes", "grybai", "гриби", "грибы", "гъби"], "produce", "mushrooms"),
    (["obst", "fruit", "fruits", "kirschen", "pflaumen", "zwetschgen", "kersen", "cerises", "prunes", "frutta", "owoce", "ovoce", "ovocie", "fruta", "frugt", "frukt", "hedelmät", "gyümölcs", "voće", "sadje", "fructe", "puuviljad", "augļi", "vaisiai", "фрукти", "фрукты", "плодове", "φρούτα"], "produce", "fruit"),
    # Bakery
    (["brot", "brötchen", "bread", "brood", "pain", "pains", "pain au levain", "hofbäckerei", "holzofenbrot", "bauernbrot", "bäckerei", "bakkerij", "bakery", "boulangerie", "pane", "panificio", "forno", "chleb", "piekarnia", "chléb", "chlieb", "pekárna", "pekáreň", "panadería", "padaria", "pão", "brød", "surdejsbrød", "bröd", "surdegsbröd", "bageri", "leipä", "leipomo", "pékség", "kenyér", "pekara", "pekarna", "brutărie", "pâine", "duona", "хліб", "пекарня", "хлеб", "пекарна"], "bakery", "bread"),
    (["kuchen", "torte", "gebäck", "pastry", "taart", "waffel", "pâtisserie", "patisserie", "gâteau", "gâteaux", "tarte", "tartes", "gaufre", "gaufres", "pasticceria", "dolci", "ciasta", "cukiernia", "pečivo", "koláče"], "bakery", "pastry"),
    (["mehl", "mühle", "muehle", "flour", "meel", "molen", "farine", "farines", "moulin", "getreide", "farina", "mulino", "mąka", "młyn", "mouka", "múka", "mlýn", "harina", "farinha", "moinho", "stenmalet mel", "hvedemel", "rugmel", "mjöl", "kvarn", "jauhot", "mylly", "malom", "liszt", "mlin", "brašno", "moară", "făină", "jahu", "milti", "miltai", "борошно", "мука", "млин"], "bakery", "flour"),
    # Honey & Pantry
    (["honig", "imker", "imkerei", "bienen", "honey", "honing", "miel", "beekeeper", "imkerij", "apiculteur", "apiculture", "rucher", "miele", "miele biologico", "apicoltura", "miód", "pasieka", "včelí med", "domácí med", "domáci med", "lesní med", "květový med", "včelařství", "včelárstvo", "včelař", "domaći med", "domači med", "mel artesanal", "mel de abelha", "apicultura", "honning", "honung", "biavl", "biodling", "hunaja", "hunajaa", "méhészet", "méz", "pčelarstvo", "čebelarstvo", "stupină", "miere", "mesindus", "mesi", "medus", "битничество", "пасіка", "мед", "пасека", "мёд", "пчелин", "μέλι"], "honey_pantry", "honey"),
    (["marmelade", "konfitüre", "fruchtaufstrich", "jam", "gelee", "gelée", "confiture", "confitures", "marmellata", "confettura", "dżem", "konfitury", "marmeláda", "džem", "mermelada", "compota", "marmelad", "syltetøj", "lekvár", "pekmez", "marmelada", "dulceață", "gem de fructe", "kodumoos", "marjamoos", "ievārījums", "uogienė", "варення", "варенье", "джем"], "honey_pantry", "jam"),
    (["rapsöl", "leinöl", "walnussöl", "ölmühle", "oelmuehle", "oil_mill", "speiseöl", "huile de colza", "huile de noix", "huile d'olive", "huilerie", "olio d'oliva", "olio extravergine", "frantoio", "frantoio oleario", "olej tłoczony", "olejarnia", "aceite de oliva", "almazara", "azeite", "lagar", "rapsolie", "rapsolja", "kallpressad olja", "rypsiöljy", "maslinovo ulje", "bučino ulje", "bučno olje", "ελαιόλαδο", "олія", "маслобойня"], "honey_pantry", "oil"),
    (["nudeln", "eiernudeln", "pasta", "pâtes", "pates", "pasta fresca", "makaron", "těstoviny", "cestoviny"], "honey_pantry", "pasta"),
    (["eingemachtes", "eingewecktes", "konserven", "senf", "essig", "chutney", "preserves", "eintopf", "conserves", "bocaux", "plats cuisinés", "plats cuisines", "moutarde", "vinaigre", "conserve", "sottoli", "przetwory", "zavařeniny", "zaváraniny"], "honey_pantry", "preserves"),
    # Drinks
    (["wein", "weingut", "winery", "wijngaard", "wijn", "vin", "vins", "vin rouge", "vin blanc", "vin rosé", "vignoble", "domaine viticole", "viticulteur", "sekt", "vino", "vini", "cantina", "azienda vinicola", "wino", "winnica", "víno", "vinařství", "vinárstvo", "bodega", "vinho", "adega", "vingård", "viinitila", "pincészet", "borászat", "vinarija", "vinska klet", "cramă", "виноробня", "винодельня", "винарна", "οινοποιείο"], "drinks", "wine"),
    (["bier", "brauerei", "brauhaus", "brauwerk", "brewery", "microbrewery", "brouwerij", "beer", "craftbeer", "bière", "bières", "biere", "bieres", "brasserie artisanale", "microbrasserie", "birra", "birrificio", "piwo", "browar", "pivo", "pivovar", "minipivovar", "cerveza", "cervecería", "cerveja", "cervejaria", "øl", "bryggeri", "mikrobryggeri", "panimo", "olut", "sörfőzde", "pivovara", "pivovarna", "berărie", "pruulikoda", "alus darītava", "alaus darykla", "броварня", "пивоварня", "пиво", "ζυθοποιείο"], "drinks", "beer"),
    (["brennerei", "destillerie", "distillery", "distillerie", "brænderi", "schnaps", "likör", "likoer", "liqueur", "liqueurs", "doppelkorn", "kornbrand", "kornbranntwein", "obstbrand", "eau-de-vie", "eau de vie", "genièvre", "peket", "gin", "whisky", "whiskey", "spirits", "stokerij", "grappa", "distilleria", "liquori", "nalewki", "destylarnia", "pálenice", "pálenica", "destiláty", "slivovice", "destilería", "destilaria", "aguardente", "destilleri", "tislaamo", "pálinkafőzde", "pálinka", "destilerija", "rakija", "țuică", "pălincă", "distilerie", "divin", "vinars", "brandy", "cognac", "дивин", "дівін", "коньяк", "бренді", "бренди", "ракия", "настоянки"], "drinks", "spirits"),
    (["cider", "apfelwein", "viez", "mosterei", "cidre", "cidrerie", "sidro", "cydr", "moštárna", "sidra", "mosteri", "siideri", "siider", "sidrs", "sidras", "сидр"], "drinks", "cider"),
    (["apfelsaft", "saft", "juice", "fruchtsaft", "jus de pomme", "jus de fruits", "jus fermier", "succo", "succhi", "soki", "sok tłoczony", "mošt", "mušt", "džus", "zumo", "æblemost", "äppelmust", "eplemost", "mehu", "mehut", "marjamehu", "tuoremehu", "gyümölcslé", "sokovi", "jabolčni sok", "suc de mere", "augļu sula", "ābolu sula", "sultys", "сік", "сок"], "drinks", "juice"),
]

L2_RU_SHORT = {
    "eggs": "Яйца",
    "raw_milk": "Сырое молоко",
    "milk": "Молоко",
    "cheese": "Сыр",
    "butter": "Масло",
    "yogurt": "Йогурт",
    "ice_cream": "Мороженое",
    "dairy_general": "Молочка",
    "beef": "Говядина",
    "pork": "Свинина",
    "poultry": "Птица",
    "game": "Дичь",
    "sausages": "Колбасы",
    "bbq_meat": "Мясо для гриля",
    "meat_general": "Мясо",
    "fish": "Рыба",
    "potatoes": "Картофель",
    "asparagus": "Спаржа",
    "strawberries": "Клубника",
    "berries": "Ягоды",
    "apples": "Яблоки",
    "vegetables": "Овощи",
    "herbs": "Зелень и травы",
    "mushrooms": "Грибы",
    "fruit": "Фрукты",
    "bread": "Хлеб",
    "pastry": "Выпечка",
    "flour": "Мука",
    "honey": "Мёд",
    "jam": "Варенье",
    "oil": "Масло",
    "pasta": "Паста",
    "preserves": "Заготовки",
    "wine": "Вино",
    "beer": "Пиво",
    "spirits": "Дистилляты",
    "cider": "Сидр",
    "juice": "Сок",
}

EXPLICIT_247_RE = re.compile(
    r"^\s*(?:(?:mo\s*-\s*su|daily|täglich|dagelijks)(?:\s*,\s*ph)?\s+)?"
    r"(?:24\s*/\s*7|00:00\s*-\s*24:00)\s*$",
    re.I,
)
TEXT_247_RE = re.compile(r"24\s*/\s*7|rund um die uhr|24\s*stunden|24\s*uur|døgnet\s+rundt|dygnet\s+runt", re.I)

PICK_YOUR_OWN_RE = re.compile(
    r"(?<![^\W\d_])("
    r"pluktuin|zelfpluk|zelf\s+plukken|"
    r"selbstpflück\w*|selbstpflueck\w*|selbst\s+pflücken|"
    r"pick[\s\-]+your[\s\-]+own|"
    r"libre[\s\-]+cueillette|auto-?cueillette|cueillette\s+à\s+la\s+ferme|"
    r"autoraccolta|raccolta\s+diretta|samozbiór|samosběr|samozber|"
    r"självplock(?:ning)?|selvpluk(?:k)?|itsepoiminta|szedd\s+magad|"
    r"culege\s+singur|autocules|samoberba|samoobiranje|isekorjamine|pašlasīšana|savitarna\s+uog|"
    r"самосбор|самозбір|самостоятелен\s+добив"
    r")(?![^\W\d_])",
    re.I,
)

# Multi-lingual organic cues in OSM name/description/label
OSM_ORGANIC_RE = re.compile(
    r"(?<![^\W\d_])("
    r"bioland|demeter|naturland|biohof|bio-hof|bio-zertifiziert|biologisch\w*|"
    r"biologico|biologica|agricoltura\s+biologica|agriculture\s+biologique|"
    r"ekologiczny|ekologiczne|ekologické|biofarma|ecologic[ăa]?|agricultur[ăa]\s+ecologic[ăa]|"
    r"økologi\w*|ekologisk\w*|ekologi|krav-?märkt|luomu(?:tila|tuote)?|luonnonmukainen|"
    r"mahe(?:talu|toode)?|bioloģisk\w*|ekologišk\w*|органічн\w*|органическ\w*|биопроизводств\w*|"
    r"ekološk\w*|ökológiai|βιολογικ\w*"
    r")(?![^\W\d_])",
    re.I,
)

OSM_RESTAURANT_RE = re.compile(
    r"(?<![^\W\d_])("
    r"restaurant|hofrestaurant|bauernrestaurant|landrestaurant|hofcaf[eé]|bauerncaf[eé]|"
    r"bauernkaffee|bauernstube|hofküche|hofkueche|gaststätte|gaststaette|boerderijrestaurant|"
    r"eetcaf[eé]|ferme[\s\-]auberge|table\s+d['’]h[ôo]tes|ristorante|trattoria|restauracja|"
    r"restaurace|reštaurácia|étterem|restoran|ravintola|restaurang|ресторан"
    r")(?![^\W\d_])",
    re.I,
)

OSM_BUFFET_RE = re.compile(
    r"(?<![^\W\d_])("
    r"frühstücksbuffet|fruehstuecksbuffet|frühstücksbüfett|frühstücksbüffet|"
    r"schlemmerbuffet|brunchbuffet|kuchenbuffet|salatbuffet|bauernbuffet|hofbuffet|"
    r"mittagsbuffet|abendbuffet|ontbijtbuffet|lunchbuffet|boerenbuffet|"
    r"breakfast\s+buffet|lunch\s+buffet|buffet|büfett|büffet|"
    r"шведский\s+стол|шведський\s+стіл|szwedzki\s+stół|bufet\s+śniadaniowy|"
    r"snídaňový\s+bufet|švédské\s+stoly|raňajkový\s+bufet|svédasztal|seisova\s+pöytä|smörgåsbord"
    r")(?![^\W\d_])",
    re.I,
)

SUPPORTED_NOTES_LANGS = ("en", "de", "nl", "fr", "ru", "uk", "it", "es", "pl", "cs", "sk", "pt")

# Localized "by appointment" OSM opening_hours values -> normalized to "by appointment"
BY_APPOINTMENT_OSM_RE = re.compile(
    r"^\s*(?:"
    r"by\s+appointment(?:\s+only)?|"
    r"etter\s+avtale|efter\s+aftale|efter\s+överenskommelse|enligt\s+överenskommelse|"
    r"sopimuksen\s+mukaan|nach\s+(?:telefonischer\s+)?(?:vereinbarung|absprache)|"
    r"op\s+afspraak|sur\s+rendez[\-\s]?vous|su\s+appuntamento|"
    r"po\s+dogovoru|uz\s+najavu|előzetes\s+bejelentkezéssel|"
    r"cu\s+programare|doar\s+cu\s+programare|po\s+wcześniejszym\s+umówieniu|"
    r"po\s+předchozí\s+domluvě|po\s+dohode|con\s+cita\s+previa|por\s+marcação|"
    r"за\s+попередньою\s+домовленістю|за\s+записом|по\s+предварительной\s+записи|по\s+договоренности|"
    r"с\s+предварителна\s+уговорка|kokkuleppel|pēc\s+pieraksta|pagal\s+susitarimą|κατόπιν\s+ραντεβού"
    r")\.?\s*$",
    re.I,
)

# Explicit non-direct / wholesale-only / online-only / aggregator descriptions in OSM
NON_DIRECT_OSM_RE = re.compile(
    r"(?:"
    r"wholesale\s+only|b2b\s+only|no\s+retail|online\s+only|webshop\s+only|"
    r"kein(?:en?)?\s+(?:hofladen|direktverkauf|einzelhandel|ladenverkauf)|"
    r"ausschließlich\s+(?:großhandel|online|b2b)|"
    r"pas\s+de\s+vente\s+(?:sur\s+place|à\s+la\s+ferme|au\s+détail)|"
    r"boutiques?\s+partenaires?|plateforme\s+en\s+ligne|"
    r"nessuna\s+vendita\s+(?:diretta|al\s+dettaglio)|"
    r"ei\s+(?:vähittäismyyntiä|vähittäiskauppaa|suoramyyntiä)|"
    r"ingen\s+(?:gårdbutik|gårdsbutik|detailsalg)|"
    r"kun\s+(?:engros|webshop)|endast\s+(?:grossist|webbshop)|"
    r"тільки\s+опт|лише\s+опт|только\s+опт|лише\s+онлайн|только\s+онлайн|без\s+роздрібн\w*|"
    r"doar\s+en-?gros|numai\s+online|tylko\s+hurt|pouze\s+velkoobchod|len\s+veľkoobchod|"
    r"csak\s+nagyker|samo\s+veleprodaja|само\s+на\s+едро|μόνο\s+χονδρική"
    r")",
    re.I,
)

SLAVIC_HONEY_COUNTRIES = {"CZ", "SK", "HR", "SI", "BA", "RS", "ME", "MK", "BG"}


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def normalize_osm_timestamp(raw_ts: Any) -> str | None:
    """Normalize OSM timestamp from osmium Unix epoch int/float or Overpass ISO string into UTC ISO-8601."""
    if raw_ts is None or raw_ts == "":
        return None
    if isinstance(raw_ts, (int, float)):
        ts_int = int(raw_ts)
        if ts_int < 946684800:
            return None
        return datetime.fromtimestamp(ts_int, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    s = str(raw_ts).strip()
    if not s:
        return None
    if s.isdigit():
        ts_int = int(s)
        if ts_int < 946684800:
            return None
        return datetime.fromtimestamp(ts_int, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    try:
        dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        else:
            dt = dt.astimezone(timezone.utc)
        return dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    except Exception:
        return None


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    r = 6371000.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return r * 2 * math.atan2(math.sqrt(a), math.sqrt(1 - a))


_EXCLUDED_ZONES_CACHE: dict[str, list[dict[str, Any]]] = {}


def _ring_bbox(ring: list[list[float]]) -> tuple[float, float, float, float]:
    lons = [pt[0] for pt in ring]
    lats = [pt[1] for pt in ring]
    return min(lats), min(lons), max(lats), max(lons)


def _point_in_ring(lon: float, lat: float, ring: list[list[float]]) -> bool:
    inside = False
    n = len(ring)
    if n < 3:
        return False
    j = n - 1
    for i in range(n):
        xi, yi = ring[i][0], ring[i][1]
        xj, yj = ring[j][0], ring[j][1]
        if (yi > lat) != (yj > lat):
            denom = yj - yi
            if denom != 0.0:
                x_intersect = (xj - xi) * (lat - yi) / denom + xi
                if lon < x_intersect:
                    inside = not inside
        j = i
    return inside


def _point_in_polygon(lon: float, lat: float, rings: list[list[list[float]]]) -> bool:
    if not rings or not _point_in_ring(lon, lat, rings[0]):
        return False
    for hole in rings[1:]:
        if _point_in_ring(lon, lat, hole):
            return False
    return True


def load_excluded_geo_zones(path: Path | None = None) -> list[dict[str, Any]]:
    """Load GeoJSON exclusion polygons (e.g. data/excluded_zones_ua.geojson) with precomputed bboxes."""
    target = path or UA_EXCLUDED_ZONES_FILE
    key = str(target.resolve())
    if key in _EXCLUDED_ZONES_CACHE:
        return _EXCLUDED_ZONES_CACHE[key]
    zones: list[dict[str, Any]] = []
    if not target.exists():
        _EXCLUDED_ZONES_CACHE[key] = zones
        return zones
    try:
        raw = json.loads(target.read_text(encoding="utf-8"))
    except Exception as exc:
        print(f"  [!] Не удалось прочитать гео-маску {target}: {exc}", flush=True)
        _EXCLUDED_ZONES_CACHE[key] = zones
        return zones

    features = raw.get("features", []) if isinstance(raw, dict) else []
    for idx, feat in enumerate(features):
        if not isinstance(feat, dict):
            continue
        geom = feat.get("geometry") or {}
        gtype = geom.get("type")
        coords = geom.get("coordinates") or []
        props = feat.get("properties") or {}
        zid = str(props.get("id") or props.get("name") or f"zone-{idx}")
        polys: list[list[list[list[float]]]] = []
        if gtype == "Polygon" and coords:
            polys.append(coords)
        elif gtype == "MultiPolygon" and coords:
            polys.extend(coords)
        for poly in polys:
            if not poly or not poly[0]:
                continue
            zones.append({
                "id": zid,
                "bbox": _ring_bbox(poly[0]),
                "rings": poly,
            })
    _EXCLUDED_ZONES_CACHE[key] = zones
    return zones


def is_point_in_excluded_geo_zones(
    lat: float,
    lon: float,
    country: str = "",
    zones: list[dict[str, Any]] | None = None,
) -> str | None:
    """Return excluded zone ID if (lat, lon) falls inside UA/Crimea exclusion mask, else None."""
    if country and country.strip().upper() != "UA":
        return None
    active_zones = zones if zones is not None else load_excluded_geo_zones()
    if not active_zones:
        return None
    for z in active_zones:
        s, w, n, e = z["bbox"]
        if not (s <= lat <= n and w <= lon <= e):
            continue
        if _point_in_polygon(lon, lat, z["rings"]):
            return z["id"]
    return None


def normalize_country_code(raw_country: str, rid: str) -> str:
    code = raw_country.strip().upper()
    code = COUNTRY_ALIASES.get(code, code)
    if code not in VALID_ISO_COUNTRIES:
        raise ValueError(
            f"Неподдерживаемый ISO-код страны '{raw_country}' для региона '{rid}'. "
            f"Добавьте код в VALID_ISO_COUNTRIES или исправьте regions.json."
        )
    return code


def load_regions() -> list[dict[str, Any]]:
    raw = json.loads(REGIONS_FILE.read_text(encoding="utf-8"))
    items = raw if isinstance(raw, list) else raw.get("regions", [])
    normalized = []
    for r in items:
        if not isinstance(r, dict) or not r.get("id"):
            continue
        rid = str(r["id"]).strip()
        raw_country = str(r.get("country") or rid.split("-")[0])
        country = normalize_country_code(raw_country, rid)

        bbox_raw = r.get("bbox")
        if isinstance(bbox_raw, dict):
            bbox = [
                float(bbox_raw["south"]),
                float(bbox_raw["west"]),
                float(bbox_raw["north"]),
                float(bbox_raw["east"]),
            ]
        elif isinstance(bbox_raw, str):
            bbox = [float(x.strip()) for x in bbox_raw.split(",")]
        elif isinstance(bbox_raw, (list, tuple)) and len(bbox_raw) == 4:
            bbox = [float(x) for x in bbox_raw]
        else:
            raise ValueError(f"Некорректный bbox для региона {rid}: {bbox_raw}")

        s, w, n, e = bbox
        if not (-90 <= s < n <= 90 and -180 <= w < e <= 180):
            raise ValueError(f"Инвертированный или некорректный bbox для региона {rid}: {bbox}")

        normalized.append({
            "id": rid,
            "name": str(r.get("name") or rid),
            "country": country,
            "enabled": bool(r.get("enabled", True)),
            "bbox": bbox,
        })
    return normalized


def normalize_exclude_tokens(entry: Any) -> set[str]:
    """Extract normalized ID variants so 5188799506, node/5188799506, osm-node-5188799506, osm.org/node/... all match."""
    val = entry.get("id") if isinstance(entry, dict) else entry
    if val is None:
        return set()
    s = str(val).strip().lower()
    if not s:
        return set()
    tokens = {s}
    url_m = re.search(r"(?:openstreetmap\.org|osm\.org)/(node|way|relation)/(\d+)", s)
    if url_m:
        t, num = url_m.group(1), url_m.group(2)
        tokens.update({f"osm-{t}-{num}", f"{t}/{num}", num})
    m = re.match(r"^(?:osm-)?(node|way|relation)[-/](\d+)$", s)
    if m:
        t, num = m.group(1), m.group(2)
        tokens.update({f"osm-{t}-{num}", f"{t}/{num}", num})
    elif s.isdigit():
        tokens.update({f"osm-node-{s}", f"osm-way-{s}", f"osm-relation-{s}", s})
    return tokens


def load_exclude_ids() -> set[str]:
    if not MANUAL_EXCLUDE_FILE.exists():
        return set()
    try:
        raw = json.loads(MANUAL_EXCLUDE_FILE.read_text(encoding="utf-8"))
    except Exception as exc:
        print(f"  [!] Не удалось прочитать {MANUAL_EXCLUDE_FILE}: {exc}")
        return set()

    entries = raw if isinstance(raw, list) else raw.get("exclude", raw.get("ids", []))
    result: set[str] = set()
    for item in entries:
        result.update(normalize_exclude_tokens(item))
    return result


def load_manual_points() -> list[dict[str, Any]]:
    if not MANUAL_POINTS_FILE.exists():
        return []
    try:
        raw = json.loads(MANUAL_POINTS_FILE.read_text(encoding="utf-8"))
    except Exception as exc:
        print(f"  [!] Не удалось прочитать {MANUAL_POINTS_FILE}: {exc}")
        return []
    items = raw if isinstance(raw, list) else raw.get("points", [])
    valid = []
    for p in items:
        if not isinstance(p, dict):
            continue
        if p.get("status") == "disabled" or p.get("enabled") is False:
            continue
        lat, lon = p.get("lat"), p.get("lon")
        if (
            isinstance(lat, (int, float))
            and isinstance(lon, (int, float))
            and -90.0 <= float(lat) <= 90.0
            and -180.0 <= float(lon) <= 180.0
        ):
            p.setdefault("source", "manual")
            valid.append(p)
    return valid


def build_overpass_query(region: dict[str, Any]) -> str:
    """
    Fast inline Overpass query:
    - Uses inline (area.c)(bbox) so Overpass applies the bbox spatial index FIRST
    - Uses nw (nodes+ways) instead of nwr to avoid heavy relation traversals
    - Drops slow building=farm / landuse=farmyard polygon scans
    """
    s, w, n, e = region["bbox"]
    bbox_str = f"{s},{w},{n},{e}"
    country = normalize_country_code(region["country"], region["id"])
    loc = f"(area.c)({bbox_str})"

    return (
        f"[out:json][timeout:{OVERPASS_QUERY_TIMEOUT}];\n"
        f'area["ISO3166-1"="{country}"]["admin_level"="2"]->.c;\n'
        "(\n"
        f'  nw["shop"="farm"]{loc};\n'
        f'  nw["farm_shop"="yes"]{loc};\n'
        f'  nw["shop"="honey"]{loc};\n'
        f'  nw["craft"~"^(brewery|winery|distillery|beekeeper|cider|oil_mill|cheese|dairy)$"]{loc};\n'
        f'  nw["amenity"="vending_machine"]["vending"~"milk|egg|food|cheese|meat|sausage|potato|vegetable|fruit|apple|strawberr|berr|asparagus|honey|bread|ice_cream|dairy|butter|farm|regional|juice|wine|cider|bbq|grill|fish",i]{loc};\n'
        f'  node["amenity"="vending_machine"]["name"~"milch|melk|eier|kartoffel|hof|boerderij|regiomat|frische|bauern|fleisch|grill|honig|käse|kaas|spargel|erdbeer",i]{loc};\n'
        f'  node["place"="farm"]["produce"]{loc};\n'
        ");\n"
        "out center meta;\n"
    )


def _get_mirror_lists() -> tuple[list[str], list[str]]:
    now = time.monotonic()
    active: list[str] = []
    cooling: list[str] = []

    base = list(OVERPASS_MIRRORS)
    if _PREFERRED_MIRROR and _PREFERRED_MIRROR in base:
        base.remove(_PREFERRED_MIRROR)
        base.insert(0, _PREFERRED_MIRROR)

    for m in base:
        if _MIRROR_COOLDOWN_UNTIL.get(m, 0.0) > now:
            cooling.append(m)
        else:
            active.append(m)

    cooling.sort(key=lambda m: _MIRROR_COOLDOWN_UNTIL.get(m, 0.0))
    return active, cooling


def _ordered_mirrors() -> list[str]:
    active, cooling = _get_mirror_lists()
    return active if active else cooling


def _soonest_mirror_wait_sec() -> float:
    now = time.monotonic()
    waits = [max(0.0, _MIRROR_COOLDOWN_UNTIL.get(m, 0.0) - now) for m in OVERPASS_MIRRORS]
    return min(waits) if waits else 0.0


def fetch_overpass(query: str, deadline_sec: int = REGION_DEADLINE_SEC) -> dict[str, Any]:
    global _PREFERRED_MIRROR
    data = urllib.parse.urlencode({"data": query}).encode("utf-8")
    last_err: Exception | None = None

    active, cooling = _get_mirror_lists()
    if not active and cooling:
        soonest_wait = _soonest_mirror_wait_sec()
        if 0.0 < soonest_wait <= OVERPASS_MAX_COOLDOWN_WAIT_SEC:
            sleep_for = soonest_wait + 0.5
            print(
                f"  [wait] Все зеркала Overpass на паузе — ждём {sleep_for:.0f}с до сброса лимита...",
                flush=True,
            )
            time.sleep(sleep_for)
            active, cooling = _get_mirror_lists()
        else:
            raise RuntimeError(
                f"Все зеркала Overpass временно на паузе (ближайшее через {max(1, int(soonest_wait))}с)"
            )

    if not active:
        raise RuntimeError("Нет доступных зеркал Overpass вне паузы")

    deadline = time.monotonic() + deadline_sec

    for mirror in active:
        remaining = deadline - time.monotonic()
        if remaining <= 5:
            raise RuntimeError(f"Истёк лимит времени региона ({deadline_sec}с). Последняя ошибка: {last_err}")

        t0 = time.monotonic()
        try:
            req = urllib.request.Request(
                mirror,
                data=data,
                headers={
                    "User-Agent": USER_AGENT,
                    "Accept": "application/json",
                    "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
                },
                method="POST",
            )
            req_timeout = min(HTTP_TIMEOUT, max(5, int(remaining) - 1))
            with _HTTP_OPENER.open(req, timeout=req_timeout) as resp:
                body = resp.read().decode("utf-8", errors="replace")
                parsed = json.loads(body)

                if "elements" not in parsed:
                    raise RuntimeError("Overpass: ответ не содержит ключ elements")

                remark = str(parsed.get("remark", "")).strip()
                if remark and ("runtime error" in remark.lower() or "timed out" in remark.lower() or not parsed["elements"]):
                    raise RuntimeError(f"Overpass (elements={len(parsed['elements'])}): {remark}")

                elapsed = time.monotonic() - t0
                _PREFERRED_MIRROR = mirror
                _MIRROR_COOLDOWN_UNTIL.pop(mirror, None)
                print(f"  [ok] {mirror} ответил за {elapsed:.1f}с", flush=True)
                return parsed
        except Exception as exc:
            last_err = exc
            if _PREFERRED_MIRROR == mirror:
                _PREFERRED_MIRROR = None
            err_str = str(exc).lower()
            if any(k in err_str for k in ("network is unreachable", "errno 101", "name or service not known", "connection refused", "502", "503", "504")):
                _MIRROR_COOLDOWN_UNTIL[mirror] = time.monotonic() + DEAD_MIRROR_COOLDOWN_SEC
                print(f"  [!] Ошибка {mirror}: {exc} (пропускаем зеркало на {DEAD_MIRROR_COOLDOWN_SEC}с)", flush=True)
            elif "429" in err_str:
                _MIRROR_COOLDOWN_UNTIL[mirror] = time.monotonic() + OVERPASS_RATE_LIMIT_COOLDOWN_SEC
                print(f"  [!] Ошибка {mirror}: {exc} (пауза зеркала {OVERPASS_RATE_LIMIT_COOLDOWN_SEC}с)", flush=True)
            elif "timed out" in err_str or "timeout" in err_str:
                _MIRROR_COOLDOWN_UNTIL[mirror] = time.monotonic() + OVERPASS_TIMEOUT_COOLDOWN_SEC
                print(f"  [!] Ошибка {mirror}: {exc} (пауза зеркала {OVERPASS_TIMEOUT_COOLDOWN_SEC}с)", flush=True)
            else:
                print(f"  [!] Ошибка {mirror}: {exc}", flush=True)

            if time.monotonic() + 1 < deadline:
                time.sleep(1)

    raise RuntimeError(f"Все зеркала Overpass недоступны. Последняя ошибка: {last_err}")


# ================= GEOFABRIK (.osm.pbf) + OSMIUM-TOOL ENGINE =================

GEOFABRIK_BASE_URL = "https://download.geofabrik.de/europe"

# Country ISO -> Geofabrik Europe slug
GEOFABRIK_COUNTRY_SLUGS: dict[str, str] = {
    "AD": "andorra",
    "AL": "albania",
    "AT": "austria",
    "BA": "bosnia-herzegovina",
    "BE": "belgium",
    "BG": "bulgaria",
    "BY": "belarus",
    "CH": "switzerland",
    "CY": "cyprus",
    "CZ": "czech-republic",
    "DE": "germany",
    "DK": "denmark",
    "EE": "estonia",
    "ES": "spain",
    "FI": "finland",
    "FR": "france",
    "GB": "great-britain",
    "GR": "greece",
    "HR": "croatia",
    "HU": "hungary",
    "IE": "ireland-and-northern-ireland",
    "IS": "iceland",
    "IT": "italy",
    "LI": "liechtenstein",
    "LT": "lithuania",
    "LU": "luxembourg",
    "LV": "latvia",
    "MC": "monaco",
    "MD": "moldova",
    "ME": "montenegro",
    "MK": "macedonia",
    "MT": "malta",
    "NL": "netherlands",
    "NO": "norway",
    "PL": "poland",
    "PT": "portugal",
    "RO": "romania",
    "RS": "serbia",
    "SE": "sweden",
    "SI": "slovenia",
    "SK": "slovakia",
    "UA": "ukraine",
    "XK": "kosovo",
}

# Fast single-state sub-extracts for targeted --region runs in large countries
GEOFABRIK_REGION_SLUGS: dict[str, str] = {
    "de-nrw-muensterland": "germany/nordrhein-westfalen",
    "de-nrw-ruhr-rhein": "germany/nordrhein-westfalen",
    "de-nrw-aachen-eifel": "germany/nordrhein-westfalen",
    "de-bw-nord": "germany/baden-wuerttemberg",
    "de-bw-sued": "germany/baden-wuerttemberg",
    "de-bayern-nord": "germany/bayern",
    "de-bayern-sued": "germany/bayern",
}

ALLOWED_OSM_CRAFTS = {
    "brewery", "winery", "distillery", "beekeeper", "cider", "oil_mill", "cheese", "dairy",
}

_OSM_VENDING_MATCH_RE = re.compile(
    r"milk|egg|food|cheese|meat|sausage|potato|vegetable|fruit|apple|strawberr|berr|"
    r"asparagus|honey|bread|ice_cream|dairy|butter|farm|regional|juice|wine|cider|bbq|grill|fish",
    re.I,
)
_OSM_VENDING_NAME_RE = re.compile(
    r"milch|melk|eier|kartoffel|hof|boerderij|regiomat|frische|bauern|fleisch|grill|honig|käse|kaas|spargel|erdbeer|"
    r"ferme|lait|fromage|latte|uova|fattoria|frantoio|mlekomat|jajkomat|mlékomat|mliekomat|farmář|farmár|leche|queso|"
    r"(?<![^\W\d_])leite(?![^\W\d_])|queijo|gårdsbutik|gårdbutik|gårdbod|gårdsutsalg|mjölk|mælk|maito|tilamyynti|tilamyymälä|tilapuoti|suoramyynti|"
    r"mljekomat|tejautomata|kmetija|молокомат|фермерськ|фермерск",
    re.I,
)


def has_osmium_cli() -> bool:
    return shutil.which("osmium") is not None


def _matches_rootfaro_osm_filter(el_type: str, tags: dict[str, str]) -> bool:
    """Exact tag filter matching the Overpass query (drops auxiliary polygon nodes like entrance=yes)."""
    if el_type not in ("node", "way"):
        return False
    shop = tags.get("shop", "").strip().lower()
    if shop in ("farm", "honey"):
        return True
    if tags.get("farm_shop", "").strip().lower() == "yes":
        return True
    if tags.get("craft", "").strip().lower() in ALLOWED_OSM_CRAFTS:
        return True
    if tags.get("amenity", "").strip().lower() == "vending_machine":
        vending_val = tags.get("vending", "")
        if vending_val and _OSM_VENDING_MATCH_RE.search(vending_val):
            return True
        if el_type == "node" and _OSM_VENDING_NAME_RE.search(tags.get("name", "")):
            return True
        return False
    if el_type == "node" and tags.get("place", "").strip().lower() == "farm" and tags.get("produce", "").strip():
        return True
    return False


def _iter_lon_lat_pairs(coords: Any):
    if not isinstance(coords, (list, tuple)) or not coords:
        return
    if isinstance(coords[0], (int, float)) and len(coords) >= 2 and isinstance(coords[1], (int, float)):
        yield float(coords[0]), float(coords[1])
        return
    for item in coords:
        yield from _iter_lon_lat_pairs(item)


def _geometry_center(geom: dict[str, Any] | None) -> tuple[float, float] | None:
    """Return (lat, lon) center matching Overpass 'out center' bbox-midpoint semantics."""
    if not isinstance(geom, dict):
        return None
    gtype = geom.get("type")
    coords = geom.get("coordinates")
    if gtype == "Point" and isinstance(coords, (list, tuple)) and len(coords) >= 2:
        return float(coords[1]), float(coords[0])
    min_lon = min_lat = float("inf")
    max_lon = max_lat = float("-inf")
    found = False
    for lon, lat in _iter_lon_lat_pairs(coords):
        found = True
        if lon < min_lon:
            min_lon = lon
        if lon > max_lon:
            max_lon = lon
        if lat < min_lat:
            min_lat = lat
        if lat > max_lat:
            max_lat = lat
    if not found:
        return None
    return (min_lat + max_lat) / 2.0, (min_lon + max_lon) / 2.0


def parse_osmium_geojsonseq_stream(lines: Iterable[str]) -> list[dict[str, Any]]:
    """Stream-parse RFC 7464 GeoJSONSeq lines from `osmium export -a type,id -f geojsonseq` into Overpass-like elements."""
    elements: list[dict[str, Any]] = []
    seen_keys: set[tuple[str, Any]] = set()
    for raw_line in lines:
        line = raw_line.lstrip("\x1e").strip()
        if not line:
            continue
        try:
            feat = json.loads(line)
        except Exception:
            continue
        props = feat.get("properties")
        if not isinstance(props, dict):
            continue
        el_type = str(props.get("@type") or "").strip().lower()
        el_id = props.get("@id")
        if el_type not in ("node", "way") or el_id is None:
            continue
        key = (el_type, el_id)
        if key in seen_keys:
            continue
        tags = {
            str(k): str(v)
            for k, v in props.items()
            if not str(k).startswith("@") and v is not None
        }
        if not _matches_rootfaro_osm_filter(el_type, tags):
            continue
        center = _geometry_center(feat.get("geometry"))
        if center is None:
            continue
        lat, lon = center
        seen_keys.add(key)
        ts_iso = normalize_osm_timestamp(props.get("@timestamp"))
        el_obj: dict[str, Any] = {
            "type": el_type,
            "id": el_id,
            "lat": lat,
            "lon": lon,
            "tags": tags,
        }
        if ts_iso:
            el_obj["timestamp"] = ts_iso
        elements.append(el_obj)
    return elements


def parse_osmium_geojsonseq(path: Path) -> list[dict[str, Any]]:
    """Parse RFC 7464 GeoJSONSeq file into Overpass-like elements."""
    with path.open("r", encoding="utf-8", errors="replace") as fh:
        return parse_osmium_geojsonseq_stream(fh)


def download_geofabrik_pbf(slug: str, dest: Path, timeout_sec: int = 180) -> Path:
    url = f"{GEOFABRIK_BASE_URL}/{slug}-latest.osm.pbf"
    last_err: Exception | None = None
    for attempt in range(1, 3):
        t0 = time.monotonic()
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT}, method="GET")
            with _HTTP_OPENER.open(req, timeout=timeout_sec) as resp, dest.open("wb") as out:
                total_bytes = 0
                while True:
                    chunk = resp.read(2 * 1024 * 1024)
                    if not chunk:
                        break
                    out.write(chunk)
                    total_bytes += len(chunk)
            if total_bytes < 10_000:
                raise RuntimeError(f"Подозрительно маленький PBF-файл ({total_bytes} байт): {url}")
            mb = total_bytes / (1024 * 1024)
            print(f"  [geofabrik] Скачано {slug} ({mb:.1f} МБ) за {time.monotonic() - t0:.1f}с", flush=True)
            return dest
        except Exception as exc:
            last_err = exc
            dest.unlink(missing_ok=True)
            print(f"  [!] Попытка {attempt}/2 скачать {url} не удалась: {exc}", flush=True)
            if attempt < 2:
                time.sleep(3)
    raise RuntimeError(f"Не удалось скачать Geofabrik {url}: {last_err}")


def extract_elements_from_pbf(raw_pbf: Path, slug: str, unlink_input: bool = True) -> list[dict[str, Any]]:
    """Filter a local .osm.pbf with `osmium tags-filter` and stream `osmium export` directly via stdout."""
    with tempfile.TemporaryDirectory(prefix="rootfaro_osm_") as tmpdir:
        tmp = Path(tmpdir)
        filtered_pbf = tmp / "filtered.osm.pbf"
        export_err = tmp / "export.err"

        t1 = time.monotonic()
        cmd_filter = [
            "osmium", "tags-filter", "--overwrite",
            "-o", str(filtered_pbf),
            str(raw_pbf),
            "nw/shop=farm",
            "nw/farm_shop=yes",
            "nw/shop=honey",
            "nw/craft=brewery,winery,distillery,beekeeper,cider,oil_mill,cheese,dairy",
            "nw/amenity=vending_machine",
            "n/place=farm",
        ]
        try:
            res_f = subprocess.run(cmd_filter, capture_output=True, text=True)
        finally:
            if unlink_input:
                raw_pbf.unlink(missing_ok=True)
        if res_f.returncode != 0:
            raise RuntimeError(f"osmium tags-filter failed ({res_f.returncode}): {res_f.stderr.strip()}")

        # Stream `osmium export` directly to stdout (avoids writing large geojsonseq file to disk)
        cmd_export = [
            "osmium", "export",
            "-a", "type,id,timestamp",
            "-f", "geojsonseq",
            str(filtered_pbf),
        ]
        with export_err.open("w", encoding="utf-8") as err_fh:
            proc = subprocess.Popen(
                cmd_export,
                stdout=subprocess.PIPE,
                stderr=err_fh,
                text=True,
                encoding="utf-8",
                errors="replace",
                bufsize=1024 * 1024,
            )
            try:
                assert proc.stdout is not None
                elements = parse_osmium_geojsonseq_stream(proc.stdout)
            finally:
                if proc.stdout is not None:
                    proc.stdout.close()
                rc = proc.wait()
                filtered_pbf.unlink(missing_ok=True)

        if rc != 0:
            err_msg = export_err.read_text(encoding="utf-8", errors="replace").strip() if export_err.exists() else ""
            raise RuntimeError(f"osmium export failed ({rc}): {err_msg}")

        print(
            f"  [osmium] Извлечено {len(elements)} релевантных объектов из {slug} за {time.monotonic() - t1:.1f}с",
            flush=True,
        )
        return elements


def fetch_geofabrik_elements(slug: str) -> list[dict[str, Any]]:
    """Download a Geofabrik PBF, filter with osmium tags-filter, stream-export geojsonseq, and clean up immediately."""
    with tempfile.TemporaryDirectory(prefix="rootfaro_pbf_") as tmpdir:
        raw_pbf = Path(tmpdir) / "input.osm.pbf"
        download_geofabrik_pbf(slug, raw_pbf)
        return extract_elements_from_pbf(raw_pbf, slug, unlink_input=True)


def _has_enough_prefetch_space(target_dir: Path) -> bool:
    try:
        return shutil.disk_usage(target_dir).free >= PREFETCH_MIN_FREE_BYTES
    except Exception:
        return False


def assign_elements_to_regions(
    elements: list[dict[str, Any]],
    regions: list[dict[str, Any]],
    allow_edge_fallback: bool = False,
) -> dict[str, list[dict[str, Any]]]:
    """Assign each country element to at most one best matching region by bbox (closest center on overlaps)."""
    by_region: dict[str, list[dict[str, Any]]] = {r["id"]: [] for r in regions}
    centers = {
        r["id"]: ((r["bbox"][0] + r["bbox"][2]) / 2.0, (r["bbox"][1] + r["bbox"][3]) / 2.0)
        for r in regions
    }
    for el in elements:
        lat = el.get("lat")
        lon = el.get("lon")
        if lat is None or lon is None:
            continue
        matched: list[dict[str, Any]] = []
        for r in regions:
            s, w, n, e = r["bbox"]
            if s <= lat <= n and w <= lon <= e:
                matched.append(r)
        if len(matched) == 1:
            by_region[matched[0]["id"]].append(el)
        elif len(matched) > 1:
            best = min(matched, key=lambda r: haversine_m(lat, lon, centers[r["id"]][0], centers[r["id"]][1]))
            by_region[best["id"]].append(el)
        elif allow_edge_fallback and regions:
            best_r = None
            best_d = 35_000.0
            for r in regions:
                s, w, n, e = r["bbox"]
                clamped_lat = min(max(lat, s), n)
                clamped_lon = min(max(lon, w), e)
                d = haversine_m(lat, lon, clamped_lat, clamped_lon)
                if d < best_d:
                    best_d = d
                    best_r = r
            if best_r is not None:
                by_region[best_r["id"]].append(el)
    return by_region


_VALID_HOST_RE = re.compile(
    r"^[a-z0-9](?:[a-z0-9\-]{0,61}[a-z0-9])?(?:\.[a-z0-9](?:[a-z0-9\-]{0,61}[a-z0-9])?)*\.[a-z]{2,}$",
    re.I,
)


def _is_strip_website_domain(host: str) -> bool:
    h = host.lower().rstrip(".")
    return any(h == dom or h.endswith("." + dom) for dom in STRIP_WEBSITE_DOMAINS)


def clean_url(url: str | None) -> str | None:
    if not url:
        return None
    u = url.strip()
    if not u or any(ch.isspace() for ch in u):
        return None
    if re.match(r"^(javascript|mailto|tel|data):", u, re.I):
        return None
    if re.match(r"^[a-z][a-z0-9+.-]*://", u, re.I):
        if not re.match(r"^https?://", u, re.I):
            return None
    else:
        if u.lower().rstrip(":/") in ("http", "https"):
            return None
        u = "https://" + u
    try:
        parsed = urllib.parse.urlparse(u)
    except Exception:
        return None
    scheme = (parsed.scheme or "").lower()
    host = (parsed.hostname or "").strip().lower().rstrip(".")
    if scheme not in ("http", "https") or not host:
        return None
    if _is_strip_website_domain(host):
        return None
    try:
        ascii_host = host.encode("idna").decode("ascii")
    except Exception:
        return None
    if not _VALID_HOST_RE.match(ascii_host):
        return None
    try:
        port = parsed.port
    except ValueError:
        return None
    netloc = f"{host}:{port}" if port is not None else host
    return urllib.parse.urlunparse((scheme, netloc, parsed.path, parsed.params, parsed.query, parsed.fragment))


def clean_phone(raw: str | None) -> str | None:
    if not raw:
        return None
    parts = [p.strip() for p in re.split(r"[;|]", str(raw)) if p.strip()]
    for part in parts:
        s = re.sub(r"^tel:\s*", "", part, flags=re.I).strip()
        s = re.sub(r"^\(\+(\d{1,3})\)", r"+\1", s)
        s = re.sub(r"\(0\)", "", s)
        s = re.sub(r"\s+", " ", s).strip()
        digits = re.sub(r"\D", "", s)
        if 7 <= len(digits) <= 15:
            return s
    return None


def clean_photo_url(val: str | None) -> str | None:
    if not val:
        return None
    u = val.strip()
    if re.match(r"^https://.+\.(jpg|jpeg|png|webp)(\?.*)?$", u, re.I):
        return u
    return None


def normalize_osm_postcode(raw_pc: str) -> str:
    pc = re.sub(r"\s+", " ", (raw_pc or "").strip().upper())
    pc = re.sub(
        r"^(?:DK|SE|NO|FI|DE|AT|CH|NL|BE|LU|FR|IT|ES|PT|PL|CZ|SK|HU|HR|SI|BA|RS|RO|BG|EE|LV|LT|D|A|B|F|I|L|N|S)-",
        "",
        pc,
    )
    return pc.strip()


def normalize_osm_city(raw_city: str) -> str:
    city = re.sub(r"\s+", " ", (raw_city or "").strip())
    tokens = city.split()
    if len(tokens) >= 2 and tokens[-1].isupper() and len(tokens[-1]) >= 4 and tokens[-1].isalpha():
        city = " ".join(tokens[:-1])
    return city.strip(" ,;-")


def normalize_osm_hours(raw_oh: str) -> str:
    oh = (raw_oh or "").strip()
    if not oh:
        return ""
    if BY_APPOINTMENT_OSM_RE.match(oh):
        return "by appointment"
    return oh


FORMER_OR_CLOSED_RE = re.compile(
    r"(?<![^\W\d_])("
    r"ehem\.?|ehemalig\w*|vormals|stillgelegt|abgerissen|"
    r"dauerhaft\s+geschlossen|geschlossen\s+seit|"
    r"former|permanently\s+closed|closed\s+permanently|"
    r"voormalig\w*|gewezen|definitief\s+gesloten|gesloten\s+sinds|"
    r"ancien(?:ne)?\s+(?:ferme|brasserie|moulin)|ferm[eé]\s+d[eé]finitivement|"
    r"зачинено\s+назавжди|закрито\s+назавжди|закрыто\s+навсегда|не\s+працює|не\s+работает|"
    r"închis\s+definitiv|inchis\s+definitiv|zamknięte\s+na\s+stałe|trvale\s+uzavřeno|"
    r"végleg\s+bezárt|trajno\s+zatvoreno|затворено\s+завинаги"
    r")(?![^\W\d_])",
    re.I,
)


def _is_past_end_date(raw_val: str, today: datetime | None = None) -> bool:
    """Return True only when OSM end_date is a parseable date strictly in the past."""
    s = (raw_val or "").strip()
    if not s:
        return False
    ref = (today or datetime.now(timezone.utc)).date()
    m = re.match(r"^(\d{4})(?:-(\d{2})(?:-(\d{2}))?)?$", s)
    if not m:
        return False
    year = int(m.group(1))
    month = int(m.group(2)) if m.group(2) else 12
    day = int(m.group(3)) if m.group(3) else 31
    if not (1 <= month <= 12):
        return False
    max_day = calendar.monthrange(year, month)[1]
    day = min(day, max_day)
    try:
        return _date(year, month, day) < ref
    except ValueError:
        return False


def has_disused_tag(tags: dict[str, str]) -> bool:
    for k in tags:
        if k.startswith(DISUSED_PREFIXES):
            return True
    if tags.get("shop", "").lower() == "vacant":
        return True
    if tags.get("abandoned", "").lower() == "yes" or tags.get("disused", "").lower() == "yes":
        return True
    if _is_past_end_date(tags.get("end_date", "")):
        return True

    is_active_retail = (
        tags.get("shop", "").lower() in ("farm", "honey")
        or tags.get("farm_shop", "").lower() == "yes"
        or tags.get("amenity", "").lower() == "vending_machine"
    )
    if tags.get("historic", "").strip() and not is_active_retail:
        return True

    text_blob = " ".join([
        tags.get("name", ""),
        tags.get("description", ""),
        tags.get("note", ""),
    ])
    if text_blob.strip() and FORMER_OR_CLOSED_RE.search(text_blob):
        return True
    return False


_FARM_TANKSTELLE_PREFIX_RE = re.compile(
    r"(?:milch|rohmilch|eier|hof|bauern|regio|frische|käse|kaese|honig|apfel|obst|wein|"
    r"gemüse|gemuese|kartoffel|fleisch|wurst|saft|joghurt|eis)[\-\s]*$",
    re.I,
)
_TANKSTELLE_RE = re.compile(r"tankstelle", re.I)


def _has_fuel_tankstelle(text: str) -> bool:
    """Match gas stations ('Aral Tankstelle', 'Tankstelle Müller') while preserving 'Milchtankstelle' / 'Eiertankstelle'."""
    for m in _TANKSTELLE_RE.finditer(text):
        before = text[max(0, m.start() - 24): m.start()]
        if _FARM_TANKSTELLE_PREFIX_RE.search(before):
            continue
        return True
    return False


def matches_chain_stopword(tags: dict[str, str]) -> bool:
    shop = tags.get("shop", "").lower()
    if shop in ("supermarket", "convenience", "beverages", "alcohol", "kiosk", "tobacco", "fuel", "department_store", "wholesale"):
        if tags.get("farm_shop", "").lower() != "yes" and tags.get("amenity", "").lower() != "vending_machine":
            return True

    # Only inspect identity fields (name/brand/operator), never free-text description
    # (prevents false positives like description="Gegenüber von Lidl" or "Besser als bei Aldi").
    haystack = " ".join([
        tags.get("name", ""),
        tags.get("brand", ""),
        tags.get("operator", ""),
    ]).lower()

    if _has_fuel_tankstelle(haystack):
        return True
    for sw in _CHAIN_SUBSTRING_STOPWORDS:
        if sw in haystack:
            return True
    if CHAIN_WORD_STOPWORDS_RE.search(haystack):
        return True
    raw_name = (tags.get("name") or "").strip()
    if (
        raw_name
        and GENERIC_GROCERY_NAME_RE.match(raw_name)
        and tags.get("farm_shop", "").lower() != "yes"
        and not tags.get("produce", "").strip()
    ):
        return True
    return False


def _token_matches_good_vending(token: str) -> bool:
    for g in GOOD_VENDING_TOKENS:
        if token == g or token.startswith(g + "_") or token.endswith("_" + g):
            return True
    return False


NON_FARM_OFFICE_VALUES = {
    "company", "ngo", "association", "it", "consulting", "financial", "insurance",
    "lawyer", "advertising", "estate_agent", "architect", "government", "foundation",
    "research", "telecommunication", "employment_agency", "accountant", "tax_advisor",
    "newspaper", "educational_institution", "travel_agent", "moving_company",
}

NON_FARM_CONFECTIONERY_RE = re.compile(
    r"choco|pralin|gelat|ijssalon|eisdiele|glacier|confiserie|bonbon|koffiebar|coffee\s*shop",
    re.I,
)

FARM_VENDING_CONTEXT_RE = re.compile(
    r"milch|melk|eier|oeuf|œuf|kartoffel|aardappel|hof|boerderij|ijsboerderij|regiomat|bauern|"
    r"fleisch|vlees|grill|honig|honing|miel|käse|kaas|fromage|spargel|erdbeer|apfel|gemüse|obst|"
    r"rohmilch|brood|boer|farm|ferme|fermier|alpe|alm|kuh|koe|hoeve|"
    r"latte|lattematica|fattoria|azienda\s+agricola|caseificio|frantoio|uova|formaggio|"
    r"mlekomat|jajkomat|gospodarstw|pasiek|serowar|"
    r"mlékomat|mliekomat|farmář|farmár|včelař|včelár|sýr|syr|vejce|vajcia|"
    r"leche|granja|queso|huevos|(?<![^\W\d_])leite(?![^\W\d_])|quinta|queijo|ovos|"
    r"gårdsbutik|gårdbutik|gårdbod|gårdsutsalg|mjölk|mælk|maito|tilamyynti|tilamyymälä|tilapuoti|suoramyynti|maatila|"
    r"mljekomat|tejautomata|opg\b|kmetija|piena\s+autom|piimaautomaat|молокомат|фермерськ|фермерск|пасік|пасек|сироварн|сыроварн",
    re.I,
)


def is_office_not_retail(tags: dict[str, str]) -> bool:
    """Reject corporate/NGO offices that lack retail shop hours or produce tags."""
    office = tags.get("office", "").strip().lower()
    if not office:
        return False
    if tags.get("amenity", "").lower() == "vending_machine":
        return False
    if tags.get("farm_shop", "").lower() == "yes" or tags.get("direct_sale", "").lower() == "yes":
        return False
    has_hours = bool(tags.get("opening_hours", "").strip())
    has_prod = bool(tags.get("produce", "").strip() or tags.get("product", "").strip())
    if office in NON_FARM_OFFICE_VALUES and not has_hours and not has_prod:
        return True
    return False


def is_non_direct_osm(tags: dict[str, str]) -> bool:
    """Reject explicit wholesale-only, no-retail, private-access, or aggregator OSM objects."""
    if tags.get("amenity", "").lower() == "vending_machine":
        return False
    has_direct_retail = (
        tags.get("shop", "").lower() in ("farm", "honey")
        or tags.get("farm_shop", "").lower() == "yes"
        or tags.get("direct_sale", "").lower() in ("yes", "only")
        or tags.get("retail", "").lower() in ("yes", "only")
    )
    if not has_direct_retail:
        if tags.get("direct_sale", "").lower() == "no" or tags.get("retail", "").lower() == "no":
            return True
        if tags.get("wholesale", "").lower() in ("yes", "only"):
            return True
        if tags.get("access", "").lower() in ("private", "no"):
            return True
    if tags.get("farm_shop", "").lower() != "yes":
        blob = " ".join([
            tags.get("name", ""),
            tags.get("description", ""),
            tags.get("note", ""),
        ])
        if blob.strip() and NON_DIRECT_OSM_RE.search(blob):
            return True
    return False


def is_valid_vending(tags: dict[str, str]) -> bool:
    if tags.get("amenity", "").lower() != "vending_machine":
        return True
    vending_raw = tags.get("vending", "").lower()
    tokens = {t.strip() for t in re.split(r"[;,\s]+", vending_raw) if t.strip()}
    name_blob = " ".join([
        tags.get("name", ""),
        tags.get("brand", ""),
        tags.get("operator", ""),
        tags.get("description", ""),
        tags.get("produce", ""),
    ]).lower()

    has_good = any(_token_matches_good_vending(t) for t in tokens)
    has_farm_name = bool(FARM_VENDING_CONTEXT_RE.search(name_blob))

    if tokens and tokens.issubset(BAD_VENDING_TOKENS) and not has_farm_name:
        return False

    if tokens == {"drinks"} and not has_farm_name:
        return False
    if tokens in ({"food"}, {"food", "drinks"}, {"drinks", "food"}) and not has_farm_name:
        if not re.search(r"hof|farm|boer|land|regiomat|metzg|fleisch|bauern|milch|eier|imker|bakker|brood|ferme", name_blob):
            return False

    non_ice_good = any(
        _token_matches_good_vending(t) and t not in ("ice_cream", "food")
        for t in tokens
    )
    if "ice_cream" in tokens and not non_ice_good and not has_farm_name:
        return False
    if NON_FARM_CONFECTIONERY_RE.search(name_blob) and not has_farm_name and not non_ice_good:
        return False

    return has_good or has_farm_name


# Custom boundary-safe patterns for short/ambiguous product keywords
_SAFE_KEYWORD_PATTERNS: dict[str, str] = {
    "eier": r"(?<![^\W\d_])(?:hühner|huehner|freiland|bio-?|hof|wachtel|enten|gänse|gaense|frisch|land|bauern)?eier(?:n)?(?![^\W\d_])",
    "boter": r"(?<![^\W\d_])(?:boeren|room|kruiden|hoeve|bio-?)?boter(?![^\W\d_])",
    "kaas": r"(?<![^\W\d_])(?:boeren|geiten|schapen|koeien|gras|kruiden|hoeve|bio-?)?kaas(?![^\W\d_])",
    "rind": r"(?<![^\W\d_])(?:weide|bio-?|hof|mutterkuh|angus|limousin|galloway|jung)?rind(?:er|ern|s)?(?![^\W\d_])",
    "schwein": r"(?<![^\W\d_])(?:bio-?|hof|stroh|freiland|duroc|bentheimer|iberico|ibérico|land|haus|mast)?schwein(?:e|en|s|efleisch|ebraten|eschnitzel)?(?![^\W\d_])",
    "ente": r"(?<![^\W\d_])(?:flug|mulard|bauern|hof|bio-?|weide)?ente(?:n)?(?![^\W\d_])",
    "pute": r"(?<![^\W\d_])(?:bio-?|hof|bauern|weide|freiland)?pute(?:n|nfleisch|nbrust)?(?![^\W\d_])",
    "gans": r"(?<![^\W\d_])(?:weihnachts|martins|bauern|hof|bio-?|weide)?(?:gans|gänse|gaense)(?![^\W\d_])",
    "worst": r"(?<![^\W\d_])(?:rook|lever|met|droge|boeren|grill|braad)?worst(?:en)?(?![^\W\d_])",
    "steak": r"(?<![^\W\d_])(?:rinder|schweine|nacken|hüft|rump|filet|grill|t-bone|rib-eye)?steaks?(?![^\W\d_])",
    "fisch": r"(?<![^\W\d_])(?:frisch|räucher|raeucher|süßwasser|suesswasser|speise|teich|hof|bio-?)?fisch(?:e|en|es)?(?![^\W\d_])",
    "kohl": r"(?<![^\W\d_])(?:weiß|weiss|rot|grün|gruen|blumen|spitz|rosen|wirsing|china|früh|spät|dauer)?kohl(?![^\W\d_])",
    "salat": r"(?<![^\W\d_])(?:feld|kopf|eisberg|blatt|pflück|endivien|kartoffel|kraut|gemüse|obst)?salat(?:e|en)?(?![^\W\d_])",
    "obst": r"(?<![^\W\d_])(?:streu|kern|stein|beeren|frisch|bio-?|hof|tafel)?obst(?![^\W\d_])",
    "brot": r"(?<![^\W\d_])(?<!bienen)(?:bauern|holzofen|vollkorn|roggen|weizen|dinkel|misch|sauerteig|land|hof|bio-?|frisch|weiß|weiss|schwarz|grau|knäcke|früchte|zwiebel|kartoffel)?brot(?:e|en)?(?![^\W\d_])",
    "torte": r"(?<![^\W\d_])(?:obst|sahne|käse|apfel|erdbeer|hof|bauern|hochzeits)?torten?(?![^\W\d_])",
    "taart": r"(?<![^\W\d_])(?:appel|vruchten|slagroom|boeren)?taart(?:en)?(?![^\W\d_])",
    "mehl": r"(?<![^\W\d_])(?:weizen|dinkel|roggen|vollkorn|back|getreide|hof|bio-?|mais|buchweizen|emmer|einkorn)?mehl(?:e)?(?![^\W\d_])",
    "mühle": r"(?<![^\W\d_])(?<!öl)(?<!oel)(?<!wind)(?<!wasser)(?<!säge)(?<!saege)(?<!kaffee)(?<!gewürz)(?<!pfeffer)(?:getreide|korn|mehl|hof|bauern|haus|mahl)?mühle(?![^\W\d_])",
    "muehle": r"(?<![^\W\d_])(?<!oel)(?<!wind)(?<!wasser)(?<!saege)(?<!kaffee)(?<!gewuerz)(?<!pfeffer)(?:getreide|korn|mehl|hof|bauern|haus|mahl)?muehle(?![^\W\d_])",
    "meel": r"(?<![^\W\d_])(?:tarwe|spelt|rogge|volkoren|bloem|bak|pannenkoeken)?meel(?![^\W\d_])",
    "molen": r"(?<![^\W\d_])(?:koren|graan|wind|water)?molen(?![^\W\d_])",
    "gelee": r"(?<![^\W\d_])(?:frucht|apfel|quitten|johannisbeer|holunder|himbeer|wein)?gelees?(?![^\W\d_])",
    "pasta": r"(?<![^\W\d_])(?:frische|hausgemachte|bio-?|eier|dinkel)?pasta(?![^\W\d_])",
    "essig": r"(?<![^\W\d_])(?:apfel|wein|obst|kräuter|frucht|himbeer|balsamico|hof|bio-?)?essig(?:e)?(?![^\W\d_])",
    "senf": r"(?<![^\W\d_])(?:honig|kräuter|feigen|bier|bauern|hof|bio-?)?senf(?![^\W\d_])",
    "wein": r"(?<![^\W\d_])(?:rot|weiß|weiss|ros[eé]|land|obst|frucht|apfel|schaum|perl|tisch|qualitäts|prädikats|bio-?|haus|hof|winzer)?wein(?:e|en|es)?(?![^\W\d_])",
    "wijn": r"(?<![^\W\d_])(?:rode|witte|ros[eé]|fruit|appel|land|streek|huis|bio-?)?wijn(?:en)?(?![^\W\d_])",
    "sekt": r"(?<![^\W\d_])(?:winzer|bio-?|haus|hof|apfel|obst|frucht)?sekt(?:e)?(?![^\W\d_])",
    "bier": r"(?<![^\W\d_])(?:craft|land|hof|haus|bio-?|natur|fest|pils|weizen|hell|dunkel|bock|keller|zwickel|alt|kölsch|märzen|radler|spezial|brauhaus)?bier(?:e|en|es)?(?![^\W\d_])",
    "beer": r"(?<![^\W\d_])(?:craft\s+|local\s+|farm\s+)?beers?(?![^\W\d_])",
    "saft": r"(?<![^\W\d_])(?:apfel|birnen|kirsch|trauben|johannisbeer|holunder|orangen|frucht|direkt|natur|bio-?|hof|streuobst|gemüse|möhren|karotten|rhabarber|quitten)?s[aä]ft(?:e|en)?(?![^\W\d_])",
    "speck": r"(?<![^\W\d_])(?:bauern|schinken|frühstücks|räucher|tiroler|kärntner|karree|bauch)?speck(?![^\W\d_])",
    "eieren": r"(?<![^\W\d_])(?:scharrel|vrije-?uitloop|bio-?|boeren|kippen)?eieren(?![^\W\d_])",
    "lachs": r"(?<![^\W\d_])(?:räucher|raeucher|bio-?|wild|frisch|see|stremel)?lachs(?:filet|forelle|en|es)?(?![^\W\d_])",
    "forelle": r"(?<![^\W\d_])(?:räucher|raeucher|lachs|regenbogen|bach|frisch|bio-?)?forelle(?![^\W\d_])",
    "forellen": r"(?<![^\W\d_])(?:räucher|raeucher|lachs|regenbogen|bach|frisch|bio-?)?forellen(?![^\W\d_])",
    "zander": r"(?<![^\W\d_])(?:frisch|räucher|raeucher|see)?zander(?:filet|s)?(?![^\W\d_])",
    "birne": r"(?<![^\W\d_])(?:tafel|streuobst|bio-?|hof|frisch|koch|most|saft|williams)?birne(?![^\W\d_])",
    "birnen": r"(?<![^\W\d_])(?:tafel|streuobst|bio-?|hof|frisch|koch|most|saft|williams)?birnen(?![^\W\d_])",
}

_SAFE_KEYWORD_PATTERNS.update({
    "pomme": r"(?<![^\W\d_])pomme(?![^\W\d_])(?!\s+de\s+terre)",
    "pommes": r"(?<![^\W\d_])pommes(?![^\W\d_])(?!\s+de\s+terre)",
    "poire": r"(?<![^\W\d_])poires?(?![^\W\d_])",
    "poires": r"(?<![^\W\d_])poires(?![^\W\d_])",
    "lait": r"(?<![^\W\d_])lait(?![^\W\d_])",
    "oeuf": r"(?<![^\W\d_])oeufs?(?![^\W\d_])",
    "oeufs": r"(?<![^\W\d_])oeufs(?![^\W\d_])",
    "œuf": r"(?<![^\W\d_])œufs?(?![^\W\d_])",
    "œufs": r"(?<![^\W\d_])œufs(?![^\W\d_])",
    "porc": r"(?<![^\W\d_])porcs?(?![^\W\d_])",
    "oie": r"(?<![^\W\d_])oies?(?![^\W\d_])",
    "pain": r"(?<![^\W\d_])pains?(?![^\W\d_])(?!\s+d['’]abeilles?)",
    "bread": r"(?<!bee\s)(?<!\w)bread(?!\w)(?!\s+kvass?)",
    "хліб": r"(?<!бджолиний\s)(?<!бджолиного\s)(?<!бджолиним\s)(?<!квас\sз\s)(?<!\w)хліб(?!\w)",
    "хлеб": r"(?<!пчелиный\s)(?<!пчелиного\s)(?<!пчелиным\s)(?<!квас\sиз\s)(?<!\w)хлеб(?!\w)",
    "pâine": r"(?<!cvas\sde\s)(?<!cvas\sdin\s)(?<!\w)pâine(?!\w)(?!\s+de\s+albine)",
    "pane": r"(?<!\w)pane(?!\w)(?!\s+d['’]api)",
    "chleb": r"(?<!\w)chleb(?!\w)(?!\s+pszczeli)",
    "chléb": r"(?<!\w)chléb(?!\w)(?!\s+včelí)",
    "pains": r"(?<![^\W\d_])pains(?![^\W\d_])",
    "tarte": r"(?<![^\W\d_])tartes?(?![^\W\d_])",
    "miel": r"(?<![^\W\d_])miels?(?![^\W\d_])",
    "pates": r"(?<![^\W\d_])p[aâ]tes(?![^\W\d_])",
    "pâtes": r"(?<![^\W\d_])pâtes(?![^\W\d_])",
    "vin": r"(?<![^\W\d_])vins?(?![^\W\d_])",
    "vins": r"(?<![^\W\d_])vins(?![^\W\d_])",
    "milk": r"(?<![^\W\d_])milk(?![^\W\d_])(?!\s+(?:stout|shake|ipa))",
    "настоянки": r"(?<![^\W\d_])настоянк[аиу](?![^\W\d_])(?!\s+(?:прополіс|прополис|бджол|пчел|восков|підмор|подмор|трав|лікувальн|лечебн))",
})

_STRICT_WORD_KEYWORDS = {
    "milk", "egg", "eggs", "cheese", "butter", "quark", "kwark", "kefir", "dairy",
    "beef", "pork", "angus", "kip", "reh", "hirsch", "game", "venison", "bbq", "meat",
    "vlees", "apple", "apples", "appel", "appels", "peren", "fruit", "fruits", "bread", "brood",
    "flour", "honey", "honing", "jam", "wine", "vin", "vins", "gin", "whisky", "whiskey",
    "spirits", "cider", "viez", "cidre", "juice", "sap", "herbs", "kruiden", "beurre",
    "dinde", "canard", "salade", "courge", "fraise", "fraises", "verger", "peket",
    "syr", "sýr", "sery", "pane", "vino", "vini", "wino", "víno", "piwo", "pivo",
    "uova", "jaja", "maso", "mäso", "karp", "kapr", "ryby", "mele", "pere", "soki", "zumo", "latte", "carne",
    "ost", "mel", "æg", "ägg", "pão", "kød", "kött", "liha", "fisk", "kala", "bær", "bär", "øl", "öl", "olut",
    "mehu", "mehut", "ovos", "sumo", "vilt", "vildt", "korv", "ärtor", "ærter",
    "sajt", "alma", "eper", "méz", "mesi", "gem", "mere", "piim", "leib", "mahl", "või", "olas", "moos",
    "сало", "сир", "сыр", "мед", "мёд", "сік", "сок", "пиво", "хліб", "хлеб", "риба", "рыба", "олія", "млин",
    "качка", "утка", "гуска", "гусь", "індик", "індичка", "индейка", "курка", "курица", "кури", "куры",
    "kaczka", "indyk", "gęś", "kachna", "krůta", "husa", "rață", "curcan", "gâscă",
    "paling", "trota", "pesce", "trout", "salmon", "pollo", "maiale", "suino", "cerdo", "porco",
    "forno", "burro", "maize", "lagar", "hentes", "talho", "sidro", "sidra", "succo", "succhi",
    "svamp", "svampe", "parsa", "peruna", "patate", "frutta", "dolci", "ciasta", "farina", "moulin",
    "rucher", "bodega", "adega", "vinho", "birra", "biere", "bieres", "bière", "bières", "grappa",
    "rakija", "bocaux", "munad", "jajka", "jajca", "vejce", "vajcia", "huevos", "tojás",
    "queso", "queijo", "juusto", "juust", "siers", "sūris", "maslo", "masło", "máslo",
    "yogurt", "yaourt", "jogurt", "boeuf", "manzo", "poulet", "poulets", "frango", "fågel", "perad",
    "gibier", "riista", "divjad", "viande", "mięso", "kjøtt", "peixe", "pescado", "zivis", "žuvis",
    "potato", "krumpli", "kartul", "chřest", "jahody", "fresas", "jagode", "maliny", "marjat",
    "maline", "marjad", "uogos", "omenat", "jabuke", "õunad", "āboli", "herneet", "povrće",
    "zioła", "örter", "yrtit", "funghi", "grzyby", "houby", "setas", "sienet", "gomba", "gljive",
    "seened", "sēnes", "grybai", "kersen", "prunes", "owoce", "ovoce", "fruta", "frugt", "frukt",
    "sadje", "fructe", "bakery", "chleb", "chléb", "chlieb", "bageri", "leipä", "kenyér", "pekara",
    "pâine", "duona", "pastry", "mouka", "harina", "kvarn", "jauhot", "mylly", "malom", "liszt",
    "brašno", "moară", "făină", "milti", "miltai", "miele", "honung", "biavl", "hunaja", "miere",
    "medus", "hillo", "lekvár", "pekmez", "azeite", "winery", "brewery", "pivovar", "panimo",
    "leche", "leite", "lapte", "maito", "piens", "divin", "skuta", "mûres", "cramă", "țuică", "sidrs",
}

SPECIFIC_MEAT_L2 = {"beef", "pork", "poultry", "game", "sausages", "bbq_meat"}
SPECIFIC_DAIRY_L2 = {"raw_milk", "milk", "cheese", "butter", "yogurt", "eggs", "ice_cream"}


def compile_product_rules() -> list[tuple[re.Pattern[str], str, str]]:
    """Compile PRODUCT_RULES into boundary-safe regexes shared by scraper.py and enricher.py."""
    compiled: list[tuple[re.Pattern[str], str, str]] = []
    for keywords, l1, l2 in PRODUCT_RULES:
        parts: list[str] = []
        for kw in keywords:
            low = kw.lower()
            if low in _SAFE_KEYWORD_PATTERNS:
                parts.append(_SAFE_KEYWORD_PATTERNS[low])
            elif len(low) <= 4 or low in _STRICT_WORD_KEYWORDS:
                parts.append(rf"(?<!\w){re.escape(low)}(?!\w)")
            else:
                parts.append(re.escape(low))
        compiled.append((re.compile("|".join(parts), re.I), l1, l2))
    return compiled


# Country-scoped short/ambiguous keywords that collide with unrelated words in other languages
# (e.g. Swedish "öl"=beer vs German "Öl"=oil; Swedish "bär"=berry vs German "Bär"=bear;
# Estonian "leib"=bread vs German "Leib"=body; Estonian "mahl"=juice vs German "Mahl"=meal;
# Hungarian "sajt"=cheese vs Croatian/Serbian "sajt"=website; Italian "latte" vs German "Latte Macchiato").
COUNTRY_SCOPED_PRODUCT_RULES: list[tuple[frozenset[str], str, str, str]] = [
    (frozenset({"SE", "FI"}), r"(?<![^\W\d_])öl(?![^\W\d_])", "drinks", "beer"),
    (frozenset({"SE", "FI"}), r"(?<![^\W\d_])bär(?![^\W\d_])", "produce", "berries"),
    (frozenset({"EE"}), r"(?<![^\W\d_])leib(?![^\W\d_])", "bakery", "bread"),
    (frozenset({"EE"}), r"(?<![^\W\d_])mahl(?![^\W\d_])", "drinks", "juice"),
    (frozenset({"LV"}), r"(?<![^\W\d_])maize(?![^\W\d_])", "bakery", "bread"),
    (frozenset({"SI"}), r"(?<![^\W\d_])moka(?![^\W\d_])", "bakery", "flour"),
    (frozenset({"HU"}), r"(?<![^\W\d_])sajt(?![^\W\d_])", "dairy_eggs", "cheese"),
    (frozenset({"PL", "HR", "RS", "BA", "SI"}), r"(?<![^\W\d_])jaja(?![^\W\d_])", "dairy_eggs", "eggs"),
    (frozenset({"IT", "CH", "SM"}), r"(?<![^\W\d_])(?:mele|pere)(?![^\W\d_])", "produce", "apples"),
    (frozenset({"IT", "CH", "SM"}), r"(?<!caff[eè]\s)(?<!cafe\s)(?<![^\W\d_])latte(?![^\W\d_])(?!\s*macchiato)", "dairy_eggs", "milk"),
    (frozenset({"NL", "BE"}), r"(?<![^\W\d_])sap(?![^\W\d_])", "drinks", "juice"),
    (frozenset({"ES", "PT"}), r"(?<![^\W\d_])aves(?![^\W\d_])", "meat", "poultry"),
    (frozenset({"PT"}), r"(?<![^\W\d_])sumo(?![^\W\d_])", "drinks", "juice"),
    (frozenset({"PT"}), r"(?<![^\W\d_])leite(?![^\W\d_])", "dairy_eggs", "milk"),
    (frozenset({"SE", "NO"}), r"(?<![^\W\d_])vilt(?![^\W\d_])", "meat", "game"),
    (frozenset({"DK"}), r"(?<![^\W\d_])vildt(?![^\W\d_])(?!\s+(?:god|godt|gode|lækkert|lækker|meget|mange|sjovt))", "meat", "game"),
    (frozenset({"GB", "IE"}), r"(?<![^\W\d_])game(?![^\W\d_])(?!\s+(?:room|play|night|show|zone|park|board))", "meat", "game"),
    (frozenset({"FI", "EE"}), r"(?<![^\W\d_])kala(?![^\W\d_])", "meat", "fish"),
    (frozenset({"FI"}), r"(?<![^\W\d_])hillo(?![^\W\d_])", "honey_pantry", "jam"),
]


def compile_country_product_rules() -> list[tuple[frozenset[str], re.Pattern[str], str, str]]:
    """Compile country-scoped product rules shared by scraper.py and enricher.py."""
    return [
        (countries, re.compile(pat, re.I), l1, l2)
        for countries, pat, l1, l2 in COUNTRY_SCOPED_PRODUCT_RULES
    ]


COMPILED_PRODUCT_RULES = compile_product_rules()
COMPILED_COUNTRY_PRODUCT_RULES = compile_country_product_rules()


def strip_redundant_generic_products(l2_list: list[str]) -> list[str]:
    """Hide generic tags (meat_general, dairy_general) when specific subtypes are already present."""
    if not l2_list:
        return []
    s = set(l2_list)
    drop: set[str] = set()
    if "meat_general" in s and (s & SPECIFIC_MEAT_L2):
        drop.add("meat_general")
    if "dairy_general" in s and (s & SPECIFIC_DAIRY_L2):
        drop.add("dairy_general")
    return [k for k in l2_list if k not in drop] if drop else list(l2_list)


def _match_rules_on_blob(blob: str, country: str = "") -> tuple[list[str], list[str]]:
    l1_set: list[str] = []
    l2_set: list[str] = []
    padded = " " + blob.lower() + " "
    cc = (country or "").upper()

    for regex, l1, l2 in COMPILED_PRODUCT_RULES:
        if regex.search(padded):
            if l1 not in l1_set:
                l1_set.append(l1)
            if l2 not in l2_set:
                l2_set.append(l2)

    if cc:
        for countries, regex, l1, l2 in COMPILED_COUNTRY_PRODUCT_RULES:
            if cc in countries and regex.search(padded):
                if l1 not in l1_set:
                    l1_set.append(l1)
                if l2 not in l2_set:
                    l2_set.append(l2)

    return l1_set, strip_redundant_generic_products(l2_set)


def extract_products_detailed(tags: dict[str, str], country: str = "") -> dict[str, list[str]]:
    structured_parts = [
        tags.get("produce", ""),
        tags.get("product", ""),
        tags.get("vending", ""),
        tags.get("craft", ""),
        tags.get("shop", ""),
        tags.get("food", ""),
        tags.get("drink", ""),
    ]
    for k, v in tags.items():
        if v.lower() in ("yes", "only") and (k.startswith("drink:") or k.startswith("produce:") or k.startswith("vending:")):
            structured_parts.append(k.split(":", 1)[1])

    inferred_parts = [
        tags.get("name", ""),
        tags.get("description", ""),
        tags.get("note", ""),
    ]

    structured_blob = " ".join(structured_parts)
    inferred_blob = " ".join(inferred_parts)

    conf_l1, conf_l2 = _match_rules_on_blob(structured_blob, country=country)
    inf_l1, inf_l2 = _match_rules_on_blob(inferred_blob, country=country)

    # Country-safe Slavic "med" (honey) only in Slavic countries (avoids DA/SV/NO "med" = "with")
    if (country or "").upper() in SLAVIC_HONEY_COUNTRIES:
        if re.search(r"(?<!\w)med(?!\w)", structured_blob, re.I):
            if "honey_pantry" not in conf_l1:
                conf_l1.append("honey_pantry")
            if "honey" not in conf_l2:
                conf_l2.append("honey")
        elif re.search(r"(?<!\w)med(?!\w)", inferred_blob, re.I):
            if "honey_pantry" not in inf_l1:
                inf_l1.append("honey_pantry")
            if "honey" not in inf_l2:
                inf_l2.append("honey")

    if tags.get("shop", "").lower() == "honey" or tags.get("craft", "").lower() == "beekeeper":
        if "honey_pantry" not in conf_l1:
            conf_l1.append("honey_pantry")
        if "honey" not in conf_l2:
            conf_l2.append("honey")

    all_l1 = list(conf_l1)
    for k in inf_l1:
        if k not in all_l1:
            all_l1.append(k)

    combined_l2 = list(conf_l2)
    for k in inf_l2:
        if k not in combined_l2:
            combined_l2.append(k)
    all_l2 = strip_redundant_generic_products(combined_l2)
    all_l2_set = set(all_l2)
    conf_l2 = [k for k in conf_l2 if k in all_l2_set]
    conf_set = set(conf_l2)
    only_inferred_l2 = [k for k in all_l2 if k not in conf_set]

    return {
        "products_l1": all_l1,
        "products_l2": all_l2,
        "confirmed_l2": conf_l2,
        "inferred_l2": only_inferred_l2,
    }


def extract_products(tags: dict[str, str], country: str = "") -> tuple[list[str], list[str]]:
    res = extract_products_detailed(tags, country=country)
    return res["products_l1"], res["products_l2"]


def extract_payments(tags: dict[str, str]) -> list[str]:
    pays: list[str] = []
    cash_keys = ("payment:cash", "payment:coins", "payment:notes")
    card_keys = (
        "payment:cards", "payment:debit_cards", "payment:credit_cards",
        "payment:girocard", "payment:maestro", "payment:visa", "payment:mastercard",
        "payment:contactless", "payment:ec_cards", "payment:v_pay",
        "payment:bancontact", "payment:dankort", "payment:bancomat",
    )
    mobile_keys = (
        "payment:apple_pay", "payment:google_pay", "payment:paypal", "payment:qr_code",
        "payment:mobilepay", "payment:swish", "payment:vipps", "payment:twint",
        "payment:payconiq", "payment:tikkie", "payment:bizum", "payment:mb_way",
    )

    if any(tags.get(k, "").lower() in ("yes", "only") for k in cash_keys):
        pays.append("cash")
    if any(tags.get(k, "").lower() in ("yes", "only") for k in card_keys):
        pays.append("card")
    if any(tags.get(k, "").lower() in ("yes", "only") for k in mobile_keys):
        pays.append("mobile")

    blob = " ".join([
        tags.get("payment:honesty_box", ""),
        tags.get("honesty_box", ""),
        tags.get("description", ""),
        tags.get("note", ""),
        tags.get("name", ""),
    ]).lower()
    if (
        tags.get("payment:honesty_box", "").lower() == "yes"
        or tags.get("honesty_box", "").lower() == "yes"
        or any(
            w in blob
            for w in (
                "vertrauenskasse", "kasse des vertrauens", "honesty box",
                "geldkistje", "zelfbediening", "selvbetjening", "självbetjäning",
            )
        )
    ):
        pays.append("honesty_box")

    return pays


def has_real_osm_name(tags: dict[str, str]) -> bool:
    for k in ("name", "official_name", "short_name"):
        v = tags.get(k, "").strip()
        if v and v.lower() not in ("farm shop", "hofladen", "vending machine", "automat"):
            return True
    return False


def build_fallback_name(
    tags: dict[str, str],
    categories: list[str],
    products_l2: list[str],
    is_24_7: bool,
    is_vending: bool,
) -> str:
    for k in ("name", "official_name", "short_name"):
        v = tags.get(k, "").strip()
        if v and v.lower() not in ("farm shop", "hofladen", "vending machine", "automat"):
            return v

    op = tags.get("operator", "").strip()
    if op and len(op) >= 3 and op.lower() not in ("private", "privat", "unknown"):
        if is_vending and "farm_shop" not in categories:
            return f"Автомат • {op}"
        return op

    prod_names = [L2_RU_SHORT[k] for k in products_l2 if k in L2_RU_SHORT][:2]
    prod_suffix = f" • {', '.join(prod_names)}" if prod_names else ""
    l2_set = set(products_l2)

    if is_vending and "farm_shop" not in categories:
        if l2_set and l2_set <= {"milk", "raw_milk"}:
            return "Молокомат 24/7" if is_24_7 else "Молокомат"
        if l2_set == {"eggs"}:
            return "Автомат с яйцами 24/7" if is_24_7 else "Автомат с яйцами"
        return f"Фермерский автомат{prod_suffix}"

    if "producer" in categories and "farm_shop" not in categories:
        craft = tags.get("craft", "").lower()
        if craft == "beekeeper" or l2_set == {"honey"}:
            return "Пасека • Мёд"
        if craft == "brewery":
            return "Крафтовая пивоварня"
        if craft == "winery":
            return "Винодельня"
        if craft == "distillery":
            return "Винокурня"
        if craft in ("cheese", "dairy"):
            return "Сыроварня"
        return f"Фермерское производство{prod_suffix}"

    if l2_set == {"honey"}:
        return "Пасека • Мёд"
    if prod_suffix:
        return f"Фермерская лавка{prod_suffix}"

    street = (tags.get("addr:street") or tags.get("addr:place") or "").strip()
    if street and len(re.findall(r"[^\W\d_]", street, re.U)) >= 2:
        return f"Фермерская лавка ({street})"
    return "Фермерская лавка"


HOSPITALITY_AMENITIES = {"pub", "bar", "restaurant", "biergarten", "cafe"}
HOSPITALITY_NAME_RE = re.compile(
    r"(?<![^\W\d_])("
    r"brauhaus|hausbrauerei|gasthofbrauerei|brauereigasthof|braugaststätte|braugaststaette|"
    r"brauereiausschank|braukeller|schankwirtschaft|gasthaus|gasthof|gaststätte|gaststaette|"
    r"biergarten|brewpub|taproom|proeflokaal|wirtshaus|wirtschaft|kneipe|taverne|"
    r"estaminet|brasserie|schänke|schaenke|schenke|lokal|pub|"
    r"weinstube|straußwirtschaft|strausswirtschaft|buschenschank|besenwirtschaft|heuriger|"
    r"hotel|hotell|resort|spa|wellness|pensiune|restauracja|karczma|hospoda|penzion|"
    r"csárda|étterem|konoba|restoran|gostilna|kafana|taverna|ravintola|"
    r"готель|отель|ресторан|паб|корчма|колиба|садиба|база\s+відпочинку|база\s+отдыха|"
    r"баня|банька|сауна|чан|чани|котедж\w*|коттедж\w*|будиночк\w*|домик\w*|відпочинк\w*|заміськ\w*\s+комплекс|загородн\w*\s+комплекс|"
    r"sauna|glamping|ταβέρνα|ξενοδοχείο"
    r")(?![^\W\d_])",
    re.I,
)
RETAIL_CUE_RE = re.compile(
    r"(hofladen|ab\s+hof|direktverkauf|flaschenverkauf|rampenverkauf|"
    r"werksverkauf|getränkeverkauf|verkauf\s+ab|winkel|takeaway|to\s*go|bottle\s*shop|"
    r"gårdbutik|gårdsbutik|gårdsbutikk|gårdbod|tilamyymälä|tilapuoti|"
    r"vendita\s+diretta|spaccio|wine\s+shop|wine\s+store|caveau|boutique\s+à\s+la\s+ferme|cellar\s+door|farm\s+shop|"
    r"фірмовий\s+магазин|фермерська\s+лавка|продаж\s+на\s+місці|фирменный\s+магазин|"
    r"magazin\s+propriu|vânzare\s+directă|vanzare\s+directa|sklep\s+firmowy|prodejna|predajňa|"
    r"mintabolt|pincebolt|prodaja\s+na\s+kućnom\s+pragu|prodajalna|tienda\s+propia|loja\s+da\s+quinta)",
    re.I,
)
TIME_START_RE = re.compile(r"(\d{1,2}):(\d{2})\s*-\s*\d{1,2}:\d{2}")


def _is_evening_only_hours(oh_raw: str) -> bool:
    if not oh_raw:
        return False
    starts = [int(m.group(1)) * 60 + int(m.group(2)) for m in TIME_START_RE.finditer(oh_raw)]
    if not starts:
        return False
    return min(starts) >= 16 * 60


def is_uncertain_takeaway_venue(
    tags: dict[str, str],
    categories: list[str],
    is_vending: bool,
    oh_raw: str,
) -> bool:
    """
    Soft check for hospitality-style producers (e.g. brewpubs / Brauhaus / wine taverns):
    returns True when the place looks like an on-site pub/restaurant without explicit
    takeaway/retail confirmation in OSM tags.
    """
    if "producer" not in categories or "farm_shop" in categories or is_vending:
        return False

    if tags.get("takeaway", "").strip().lower() in ("yes", "only"):
        return False
    if tags.get("direct_sale", "").strip().lower() in ("yes", "only"):
        return False
    if tags.get("retail", "").strip().lower() in ("yes", "only"):
        return False
    if tags.get("shop", "").strip().lower() not in ("", "no"):
        return False

    text_blob = " ".join([
        tags.get("name", ""),
        tags.get("description", ""),
        tags.get("note", ""),
    ])
    if RETAIL_CUE_RE.search(text_blob):
        return False

    amenity = tags.get("amenity", "").strip().lower()
    if amenity in HOSPITALITY_AMENITIES:
        return True
    if tags.get("tourism", "").strip().lower() in ("hotel", "guest_house", "resort", "motel", "chalet"):
        return True
    if HOSPITALITY_NAME_RE.search(tags.get("name", "")):
        return True
    if tags.get("craft", "").strip().lower() in ("brewery", "winery", "distillery", "cider") and _is_evening_only_hours(oh_raw):
        return True

    return False


def normalize_osm_element(
    el: dict[str, Any],
    region: dict[str, Any],
    exclude_ids: set[str],
) -> tuple[dict[str, Any] | None, str | None]:
    """Return (point_dict, quarantine_reason). If reason is None, point is active."""
    el_type = el.get("type", "node")
    el_id = el.get("id")
    raw_tags = el.get("tags") or {}
    tags: dict[str, str] = {str(k): str(v) for k, v in raw_tags.items() if v is not None}

    lat = el.get("lat")
    lon = el.get("lon")
    if lat is None or lon is None:
        center = el.get("center") or {}
        lat = center.get("lat")
        lon = center.get("lon")
    if lat is None or lon is None:
        return None, "no_coordinates"

    point_id = f"osm-{el_type}-{el_id}"
    osm_url = f"https://www.openstreetmap.org/{el_type}/{el_id}"
    osm_ts = normalize_osm_timestamp(el.get("timestamp"))

    id_candidates = {point_id.lower(), f"{el_type}/{el_id}".lower(), str(el_id)}
    if id_candidates & exclude_ids:
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "manual_blacklist",
        }, "manual_blacklist"

    if region["country"] == "UA":
        excl_zone = is_point_in_excluded_geo_zones(float(lat), float(lon), "UA")
        if excl_zone:
            return {
                "id": point_id,
                "name": tags.get("name") or point_id,
                "lat": round(float(lat), 6),
                "lon": round(float(lon), 6),
                "region_id": region["id"],
                "osm_url": osm_url,
                "excluded_zone": excl_zone,
                "quarantine_reason": "excluded_zone_ua",
            }, "excluded_zone_ua"

    if has_disused_tag(tags):
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "disused_or_closed",
        }, "disused_or_closed"

    if (
        tags.get("craft", "").strip().lower() == "brewery"
        and tags.get("shop", "").strip().lower() != "farm"
        and tags.get("farm_shop", "").strip().lower() != "yes"
        and re.search(r"(?<![^\W\d_])(?:прат|пат|оао|зао|ват|зат)(?![^\W\d_])", tags.get("name", ""), re.I)
    ):
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "industrial_corporate_brewery",
        }, "industrial_corporate_brewery"

    if matches_chain_stopword(tags):
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "retail_or_chain_stopword",
        }, "retail_or_chain_stopword"

    if is_office_not_retail(tags):
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "office_not_retail",
        }, "office_not_retail"

    if is_non_direct_osm(tags):
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "non_direct_or_wholesale",
        }, "non_direct_or_wholesale"

    if not is_valid_vending(tags):
        return {
            "id": point_id,
            "name": tags.get("name") or point_id,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "non_farm_vending",
        }, "non_farm_vending"

    addr_country = tags.get("addr:country", "").strip().upper()
    addr_country = COUNTRY_ALIASES.get(addr_country, addr_country)
    if addr_country and len(addr_country) == 2 and addr_country != region["country"]:
        return None, "wrong_country_tag"

    categories: list[str] = []
    shop = tags.get("shop", "").lower()
    craft = tags.get("craft", "").lower()
    amenity = tags.get("amenity", "").lower()
    has_produce = tags.get("produce", "").strip().lower() not in ("", "no")

    if shop in ("farm", "honey") or tags.get("farm_shop", "").lower() == "yes" or (
        (tags.get("building", "").lower() == "farm"
         or tags.get("place", "").lower() == "farm"
         or tags.get("landuse", "").lower() == "farmyard")
        and has_produce
    ):
        categories.append("farm_shop")

    if craft in ("brewery", "winery", "distillery", "beekeeper", "cider", "oil_mill", "cheese", "dairy"):
        categories.append("producer")

    oh_raw = normalize_osm_hours(tags.get("opening_hours", ""))
    oh_self = normalize_osm_hours(tags.get("opening_hours:self_service") or tags.get("opening_hours:vending") or "")

    has_247_hours = bool(EXPLICIT_247_RE.search(oh_raw)) or bool(EXPLICIT_247_RE.search(oh_self))
    has_restricted_hours = bool(oh_raw) and not has_247_hours
    text_247_blob = " ".join([tags.get("name", ""), tags.get("description", "")])
    has_247_text = bool(TEXT_247_RE.search(text_247_blob))

    is_24_7 = has_247_hours or (amenity == "vending_machine" and has_247_text and not has_restricted_hours)
    is_vending = (amenity == "vending_machine") or bool(oh_self)

    if is_vending:
        categories.append("vending")

    if not categories:
        if craft:
            categories.append("producer")
        elif amenity == "vending_machine":
            categories.append("vending")
        else:
            categories.append("farm_shop")

    website = clean_url(tags.get("website") or tags.get("contact:website") or tags.get("url"))
    phone = clean_phone(tags.get("phone") or tags.get("contact:phone"))
    email = (tags.get("email") or tags.get("contact:email") or "").strip() or None

    takeaway_uncertain = is_uncertain_takeaway_venue(tags, categories, is_vending, oh_raw)
    has_real_website = bool(website and not is_social_or_messenger_url(website))

    if "producer" in categories and "farm_shop" not in categories and not is_24_7:
        if takeaway_uncertain and not has_real_website and not phone and not email:
            return {
                "id": point_id,
                "name": tags.get("name") or point_id,
                "region_id": region["id"],
                "osm_url": osm_url,
                "tags": tags,
                "quarantine_reason": "hospitality_no_contacts_or_takeaway",
            }, "hospitality_no_contacts_or_takeaway"
        if not has_real_website and not phone and not email and not oh_raw:
            return {
                "id": point_id,
                "name": tags.get("name") or point_id,
                "region_id": region["id"],
                "osm_url": osm_url,
                "tags": tags,
                "quarantine_reason": "producer_no_contacts_or_hours",
            }, "producer_no_contacts_or_hours"

    prod_info = extract_products_detailed(tags, country=region["country"])
    products_l1 = prod_info["products_l1"]
    products_l2 = prod_info["products_l2"]
    confirmed_l2 = prod_info["confirmed_l2"]
    inferred_l2 = prod_info["inferred_l2"]

    payments = extract_payments(tags)

    street = (tags.get("addr:street") or tags.get("addr:place") or "").strip()
    housenumber = tags.get("addr:housenumber", "").strip()
    postcode = normalize_osm_postcode(tags.get("addr:postcode", ""))
    city = normalize_osm_city(
        tags.get("addr:city")
        or tags.get("addr:village")
        or tags.get("addr:town")
        or tags.get("addr:hamlet")
        or ""
    )

    street_has_letters = len(re.findall(r"[^\W\d_]", street, re.U)) >= 2
    if street_has_letters and housenumber and re.fullmatch(r"s\.?n\.?c\.?", housenumber, re.I):
        street_part = f"{street}, snc"
    elif street_has_letters:
        street_part = " ".join(x for x in (street, housenumber) if x)
    else:
        street_part = ""
    city_part = " ".join(x for x in (postcode, city) if x)

    # Avoid emitting a bare postcode (e.g. "09088") or bare house number (e.g. "4, 31500") as a formatted address
    if street_part:
        formatted_addr = ", ".join(x for x in (street_part, city_part) if x) or None
    elif city:
        formatted_addr = city_part or city
    else:
        formatted_addr = None

    name_and_desc = " ".join([
        tags.get("name", ""),
        tags.get("description", ""),
        tags.get("organic", ""),
        tags.get("label", ""),
    ])

    organic = (
        tags.get("organic", "").lower() in ("yes", "only")
        or tags.get("bio", "").lower() == "yes"
        or bool(OSM_ORGANIC_RE.search(name_and_desc))
    )

    seasonal_tag = tags.get("seasonal", "").strip().lower()
    seasonal = (
        (bool(seasonal_tag) and seasonal_tag != "no")
        or (bool(products_l2) and set(products_l2).issubset({"strawberries", "asparagus"}))
        or bool(re.search(r"\b(mar|apr|may|jun|jul|aug|sep|oct)\s*-\s*(may|jun|jul|aug|sep|oct|nov)\b", oh_raw, re.I))
    )

    self_service = (
        tags.get("self_service", "").lower() in ("yes", "only")
        or "honesty_box" in payments
        or amenity == "vending_machine"
        or bool(re.search(r"gårdbod|selvbetjening|självbetjäning|itsepalvelu|vejbod", name_and_desc, re.I))
    )

    own_production = (
        "producer" in categories
        or tags.get("farm", "").lower() == "yes"
        or tags.get("direct_sale", "").lower() == "yes"
        or has_produce
    )

    pick_your_own = (
        tags.get("pick_your_own", "").lower() in ("yes", "only")
        or tags.get("self_harvest", "").lower() in ("yes", "only")
        or bool(PICK_YOUR_OWN_RE.search(" ".join([tags.get("name", ""), tags.get("description", ""), tags.get("note", "")])))
    )

    photos = []
    for img_key in ("image", "image:0"):
        purl = clean_photo_url(tags.get(img_key))
        if purl and purl not in photos:
            photos.append(purl)

    gmo_free = (
        tags.get("gmo_free", "").lower() in ("yes", "only")
        or any(k in name_and_desc.lower() for k in ("ohne gentechnik", "gentechnikfrei", "non-gmo", "gmo-vrij"))
    )

    notes_i18n: dict[str, str] = {}
    for _lang in SUPPORTED_NOTES_LANGS:
        _lval = (tags.get(f"description:{_lang}") or "").strip()
        if _lval:
            notes_i18n[_lang] = _lval
    notes = (
        tags.get("description")
        or notes_i18n.get("en")
        or notes_i18n.get("de")
        or notes_i18n.get("ru")
        or ""
    ).strip() or None
    gastro_blob = " ".join([
        tags.get("name", ""),
        tags.get("description", ""),
        tags.get("note", ""),
    ])
    amenities = {
        "tasting": tags.get("tasting", "").lower() == "yes",
        "tours": (tags.get("tourism", "").lower() == "attraction" or tags.get("guided_tours", "").lower() == "yes"),
        "parking": tags.get("parking", "").lower() in ("yes", "surface", "customers"),
        "workshops": False,
        "restaurant": (
            tags.get("restaurant", "").lower() in ("yes", "only")
            or (tags.get("amenity", "").lower() in ("restaurant", "cafe") and "farm_shop" in categories)
            or bool(OSM_RESTAURANT_RE.search(gastro_blob))
        ),
        "buffet": (
            tags.get("buffet", "").lower() in ("yes", "only")
            or bool(OSM_BUFFET_RE.search(gastro_blob))
        ),
    }

    name_is_fallback = not has_real_osm_name(tags)
    name = build_fallback_name(tags, categories, products_l2, is_24_7, is_vending)

    has_address = bool(formatted_addr)
    has_hours = bool(oh_raw or oh_self)
    has_contact = bool(phone or (website and not is_social_or_messenger_url(website)))
    has_confirmed_products = bool(confirmed_l2)
    quality_score = (
        (25 if has_address else 0)
        + (25 if has_hours else 0)
        + (25 if has_contact else 0)
        + (25 if has_confirmed_products else (10 if products_l2 else 0))
    )

    if quality_score == 0 and not products_l1 and not products_l2:
        return {
            "id": point_id,
            "name": name,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "empty_card_no_data",
        }, "empty_card_no_data"

    if (
        not is_24_7
        and not has_address
        and not has_hours
        and not has_contact
        and not has_confirmed_products
    ):
        return {
            "id": point_id,
            "name": name,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "empty_inferred_only_card",
        }, "empty_inferred_only_card"

    if (
        "producer" in categories
        and "farm_shop" not in categories
        and not is_24_7
        and not has_contact
        and not email
        and not has_address
    ):
        return {
            "id": point_id,
            "name": name,
            "region_id": region["id"],
            "osm_url": osm_url,
            "quarantine_reason": "producer_no_contacts_or_address",
        }, "producer_no_contacts_or_address"

    if not products_l1 and not products_l2 and not has_real_website and not is_24_7:
        if not has_contact or not has_hours:
            return {
                "id": point_id,
                "name": name,
                "region_id": region["id"],
                "osm_url": osm_url,
                "quarantine_reason": "empty_products_incomplete",
            }, "empty_products_incomplete"

    point: dict[str, Any] = {
        "id": point_id,
        "name": name,
        "name_is_fallback": name_is_fallback,
        "lat": round(float(lat), 6),
        "lon": round(float(lon), 6),
        "region_id": region["id"],
        "country": region["country"],
        "categories": categories,
        "craft": craft or None,
        "is_24_7": is_24_7,
        "is_vending": is_vending,
        "products_l1": products_l1,
        "products_l2": products_l2,
        "products_confirmed": confirmed_l2,
        "products_inferred": inferred_l2,
        "hours": {
            "shop": oh_raw if ("farm_shop" in categories or "producer" in categories) and oh_raw else None,
            "self_service": oh_self or (oh_raw if is_vending and oh_raw else None),
            "raw": oh_raw or oh_self or None,
        },
        "payments": payments,
        "address": {
            "street": street_part or None,
            "postcode": postcode or None,
            "city": city or None,
            "formatted": formatted_addr,
        },
        "contacts": {
            "website": website,
            "phone": phone,
        },
        "amenities": amenities,
        "notes": notes,
        **({"notes_i18n": notes_i18n} if notes_i18n else {}),
        "organic": organic,
        "gmo_free": gmo_free,
        "seasonal": seasonal,
        "self_service": self_service,
        "own_production": own_production,
        "pick_your_own": pick_your_own,
        "preorder": tags.get("reservation", "").lower() in ("yes", "required"),
        "takeaway_uncertain": takeaway_uncertain,
        "photos": photos,
        "data_quality": {
            "score": quality_score,
            "has_address": has_address,
            "has_hours": has_hours,
            "has_contact": has_contact,
            "has_confirmed_products": has_confirmed_products,
        },
        "source": "osm",
        "osm_url": osm_url,
        **({"osm_timestamp": osm_ts} if osm_ts else {}),
    }
    return point, None


def richness_score(p: dict[str, Any]) -> int:
    score = 0
    if str(p.get("source", "")).startswith("manual"):
        score += 100
    if p.get("contacts", {}).get("website"):
        score += 10
    if p.get("contacts", {}).get("phone"):
        score += 5
    if p.get("hours", {}).get("raw"):
        score += 8
    if p.get("address", {}).get("formatted"):
        score += 6
    score += len(p.get("products_confirmed") or p.get("products_l2") or []) * 3
    score += len(p.get("payments") or []) * 2
    score += len(p.get("photos") or []) * 10
    return score


def _names_similar(a: str, b: str) -> bool:
    na = re.sub(r"[^\w\s]", " ", (a or "").lower()).strip()
    nb = re.sub(r"[^\w\s]", " ", (b or "").lower()).strip()
    na = re.sub(r"\s+", " ", na)
    nb = re.sub(r"\s+", " ", nb)
    if not na or not nb:
        return False
    if na == nb:
        return True
    if len(na) >= 5 and len(nb) >= 5 and (na in nb or nb in na):
        return True
    ta = {t for t in na.split() if len(t) >= 3}
    tb = {t for t in nb.split() if len(t) >= 3}
    if ta and tb:
        overlap = len(ta & tb) / min(len(ta), len(tb))
        return overlap >= 0.6
    return False


def dedupe_points(points: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_id: dict[str, dict[str, Any]] = {}
    for p in points:
        pid = p["id"]
        if pid not in by_id:
            by_id[pid] = p
        else:
            existing = by_id[pid]
            if str(p.get("source", "")).startswith("manual") and not str(existing.get("source", "")).startswith("manual"):
                by_id[pid] = p
            elif richness_score(p) > richness_score(existing):
                by_id[pid] = p

    unique = list(by_id.values())
    cell_scale = 2000.0
    grid: dict[tuple[str, int, int], list[dict[str, Any]]] = defaultdict(list)
    kept: list[dict[str, Any]] = []

    for p in sorted(unique, key=richness_score, reverse=True):
        country = str(p.get("country") or "")
        plat, plon = float(p["lat"]), float(p["lon"])
        gx, gy = int(math.floor(plat * cell_scale)), int(math.floor(plon * cell_scale))
        pname = (p.get("name") or "").strip().lower()
        pcats = set(p.get("categories") or [])
        pprods = set(p.get("products_l2") or [])

        is_dup = False
        p_norm = re.sub(r"\s+", " ", re.sub(r"[^\w\s]", " ", pname)).strip()
        p_is_fallback = bool(p.get("name_is_fallback"))
        cos_lat = max(0.2, math.cos(math.radians(plat)))
        dy_span = max(2, int(math.ceil(45.0 / ((111320.0 / cell_scale) * cos_lat))))
        for dx in (-1, 0, 1):
            if is_dup:
                break
            for dy in range(-dy_span, dy_span + 1):
                for k in grid.get((country, gx + dx, gy + dy), ()):
                    dist = haversine_m(k["lat"], k["lon"], plat, plon)
                    if dist > 45.0:
                        continue
                    kname = (k.get("name") or "").strip().lower()
                    k_norm = re.sub(r"\s+", " ", re.sub(r"[^\w\s]", " ", kname)).strip()
                    kcats = set(k.get("categories") or [])
                    kprods = set(k.get("products_l2") or [])
                    if dist <= 25.0 and pname and pname == kname and (pcats & kcats):
                        if pcats == {"vending"} and kcats == {"vending"} and pprods and kprods and not (pprods & kprods):
                            continue
                        is_dup = True
                        break
                    if (
                        dist <= 45.0
                        and p_norm
                        and len(p_norm) >= 4
                        and p_norm == k_norm
                        and not p_is_fallback
                        and not k.get("name_is_fallback")
                        and (pcats & kcats)
                    ):
                        if pcats == {"vending"} and kcats == {"vending"} and pprods and kprods and not (pprods & kprods):
                            continue
                        is_dup = True
                        break
                    if dist <= 18.0 and _names_similar(pname, kname) and (pcats & kcats):
                        if (pprods & kprods) or (not pprods and not kprods):
                            is_dup = True
                            break
                if is_dup:
                    break

        if not is_dup:
            kept.append(p)
            grid[(country, gx, gy)].append(p)

    return kept


def stable_manual_id(rid: str, mp: dict[str, Any]) -> str:
    raw_key = f"{mp.get('name', '')}|{round(float(mp['lat']), 6)}|{round(float(mp['lon']), 6)}"
    digest = hashlib.md5(raw_key.encode("utf-8")).hexdigest()[:10]
    return f"manual-{rid}-{digest}"


L2_TO_L1_MAP: dict[str, str] = {l2: l1 for _, l1, l2 in PRODUCT_RULES}


def normalize_manual_point(mp: dict[str, Any], region: dict[str, Any]) -> dict[str, Any]:
    """Fill missing schema fields for lightweight manual entries in data/manual/points.json."""
    out = dict(mp)
    rid = region["id"]
    out.setdefault("region_id", rid)
    out.setdefault("country", region["country"])
    out.setdefault("source", "manual")
    out["lat"] = round(float(out["lat"]), 6)
    out["lon"] = round(float(out["lon"]), 6)
    out.setdefault("id", stable_manual_id(rid, out))

    is_24_7 = bool(out.get("is_24_7"))
    is_vending = bool(out.get("is_vending"))
    cats = list(out.get("categories") or [])
    if not cats:
        cats = ["vending"] if (is_vending or is_24_7) else ["farm_shop"]
    out["categories"] = cats
    out["is_24_7"] = is_24_7
    out["is_vending"] = is_vending or ("vending" in cats)

    l2 = strip_redundant_generic_products(list(out.get("products_l2") or []))
    l1 = list(out.get("products_l1") or [])
    for k2 in l2:
        k1 = L2_TO_L1_MAP.get(k2)
        if k1 and k1 not in l1:
            l1.append(k1)
    out["products_l1"] = l1
    out["products_l2"] = l2
    out.setdefault("products_confirmed", list(l2))
    out.setdefault("products_inferred", [])

    raw_hours = out.get("hours")
    if isinstance(raw_hours, str):
        oh = raw_hours.strip()
        out["hours"] = {
            "shop": oh if ("farm_shop" in cats or "producer" in cats) else None,
            "self_service": oh if out["is_vending"] else None,
            "raw": oh or None,
        }
    elif isinstance(raw_hours, dict):
        out["hours"] = {
            "shop": raw_hours.get("shop"),
            "self_service": raw_hours.get("self_service"),
            "raw": raw_hours.get("raw") or raw_hours.get("shop") or raw_hours.get("self_service"),
        }
    else:
        oh = "24/7" if is_24_7 else None
        out["hours"] = {"shop": None, "self_service": oh if out["is_vending"] else None, "raw": oh}

    raw_addr = out.get("address")
    if isinstance(raw_addr, str):
        fmt = raw_addr.strip() or None
        out["address"] = {"street": fmt, "postcode": None, "city": None, "formatted": fmt}
    elif isinstance(raw_addr, dict):
        street = raw_addr.get("street")
        pc = raw_addr.get("postcode")
        city = raw_addr.get("city")
        city_part = " ".join(x for x in (pc, city) if x)
        fmt = raw_addr.get("formatted") or (", ".join(x for x in (street, city_part) if x) or None)
        out["address"] = {"street": street, "postcode": pc, "city": city, "formatted": fmt}
    else:
        out["address"] = {"street": None, "postcode": None, "city": None, "formatted": None}

    raw_contacts = out.get("contacts")
    if not isinstance(raw_contacts, dict):
        raw_contacts = {}
    out["contacts"] = {
        "website": clean_url(raw_contacts.get("website") or out.pop("website", None)),
        "phone": clean_phone(raw_contacts.get("phone") or out.pop("phone", None)),
    }

    out.setdefault("payments", [])
    out.setdefault("amenities", {"tasting": False, "tours": False, "parking": False, "workshops": False, "restaurant": False, "buffet": False})
    out.setdefault("notes", None)
    out.setdefault("organic", False)
    out.setdefault("gmo_free", False)
    out.setdefault("seasonal", False)
    out.setdefault("self_service", out["is_vending"] or ("honesty_box" in out["payments"]))
    out.setdefault("own_production", True)
    out.setdefault("pick_your_own", False)
    out.setdefault("preorder", False)
    out.setdefault("takeaway_uncertain", False)
    out.setdefault("photos", [])
    out.setdefault("name_is_fallback", False)

    has_address = bool(out["address"].get("formatted"))
    has_hours = bool(out["hours"].get("raw") or out["hours"].get("shop") or out["hours"].get("self_service") or is_24_7)
    site = out["contacts"].get("website")
    has_contact = bool(out["contacts"].get("phone") or (site and not is_social_or_messenger_url(site)))
    has_confirmed = bool(out.get("products_confirmed") or l2)
    out["data_quality"] = {
        "score": (25 if has_address else 0) + (25 if has_hours else 0) + (25 if has_contact else 0) + (25 if has_confirmed else 0),
        "has_address": has_address,
        "has_hours": has_hours,
        "has_contact": has_contact,
        "has_confirmed_products": has_confirmed,
    }
    return out


def merge_manual_for_region(
    auto_points: list[dict[str, Any]],
    manual_points: list[dict[str, Any]],
    region: dict[str, Any],
) -> list[dict[str, Any]]:
    rid = region["id"]
    s, w, n, e = region["bbox"]
    region_manuals = []
    for mp in manual_points:
        m_rid = mp.get("region_id")
        if m_rid == rid or (not m_rid and s <= mp["lat"] <= n and w <= mp["lon"] <= e):
            copy_mp = dict(mp)
            copy_mp.setdefault("region_id", rid)
            copy_mp.setdefault("country", region["country"])
            copy_mp.setdefault("source", "manual")
            region_manuals.append(copy_mp)

    if not region_manuals:
        return list(auto_points)

    merged = list(auto_points)
    for mp in region_manuals:
        matched_idx = None
        mp_id = mp.get("id")
        mp_name = str(mp.get("name") or "")
        force_nearby = bool(mp.get("override_nearby"))

        if mp_id:
            for idx, ap in enumerate(merged):
                if ap.get("id") == mp_id:
                    matched_idx = idx
                    break

        if matched_idx is None:
            best_dist = 40.0
            for idx, ap in enumerate(merged):
                dist = haversine_m(ap["lat"], ap["lon"], mp["lat"], mp["lon"])
                if dist <= best_dist:
                    if force_nearby or (mp_name and _names_similar(mp_name, str(ap.get("name") or ""))):
                        best_dist = dist
                        matched_idx = idx

        if matched_idx is not None:
            if force_nearby:
                print(
                    f"  [manual] override_nearby: '{mp_name or mp_id}' заменил '{merged[matched_idx].get('name')}' ({merged[matched_idx].get('id')})",
                    flush=True,
                )
            combined = dict(merged[matched_idx])
            for k, v in mp.items():
                if k == "override_nearby":
                    continue
                if v not in (None, "", [], {}):
                    combined[k] = v
            combined["source"] = "manual_override"
            merged[matched_idx] = combined
        else:
            mp.pop("override_nearby", None)
            merged.append(normalize_manual_point(mp, region))

    return dedupe_points(merged)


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


def write_json(path: Path, payload: Any, compact: bool = False) -> None:
    if compact:
        text = json.dumps(payload, ensure_ascii=False, separators=(",", ":")) + "\n"
    else:
        text = json.dumps(payload, ensure_ascii=False, indent=2) + "\n"
    atomic_write_text(path, text)


def rebuild_global_outputs(
    all_regions: list[dict[str, Any]],
    quarantine_reasons_by_region: dict[str, Counter],
    excluded_counts_by_region: dict[str, int],
    partial_run: bool = False,
    failed_regions: set[str] | None = None,
    touched_countries: set[str] | None = None,
) -> tuple[int, int]:
    """
    Rebuild per-country shards (data/countries/<cc>.json), index.json, and REPORT.md.
    - On partial runs (`touched_countries` provided), untouched countries with an existing shard
      keep their enriched shard intact instead of being overwritten with raw un-enriched OSM data.
    - Touched countries are written only when their serialized points actually changed.
    Returns (total_unique_points, written_country_shards).
    """
    updated_at = utc_now_iso()
    failed_set = set(failed_regions or ())
    touched_set = {c.upper() for c in touched_countries} if touched_countries is not None else None

    regions_by_country: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in all_regions:
        regions_by_country[r["country"]].append(r)

    COUNTRIES_DIR.mkdir(parents=True, exist_ok=True)
    region_summaries: list[dict[str, Any]] = []
    failed_without_data: list[dict[str, Any]] = []
    country_summaries: list[dict[str, Any]] = []
    total_unique_points = 0
    written_shards = 0

    for cc in sorted(regions_by_country.keys()):
        cc_low = cc.lower()
        shard_path = COUNTRIES_DIR / f"{cc_low}.json"
        rel_file = f"data/countries/{cc_low}.json"
        c_regions = regions_by_country[cc]

        is_untouched = (touched_set is not None) and (cc not in touched_set) and shard_path.exists()
        c_pts: list[dict[str, Any]] = []

        if is_untouched:
            # Fast path: preserve existing (already enriched!) country shard untouched
            try:
                sp = json.loads(shard_path.read_text(encoding="utf-8"))
                c_pts = sp.get("points", []) if isinstance(sp, dict) else sp
                if cc == "UA" and load_excluded_geo_zones():
                    filtered_ua = [
                        pt for pt in c_pts
                        if not is_point_in_excluded_geo_zones(float(pt["lat"]), float(pt["lon"]), "UA")
                    ]
                    if len(filtered_ua) != len(c_pts):
                        c_pts = filtered_ua
                        write_json(
                            shard_path,
                            {
                                "updated_at": updated_at,
                                "country": cc,
                                "count": len(c_pts),
                                "points": c_pts,
                            },
                            compact=True,
                        )
                        written_shards += 1
            except Exception:
                is_untouched = False

        if is_untouched:
            pts_by_rid: dict[str, list[dict[str, Any]]] = defaultdict(list)
            for p in c_pts:
                pts_by_rid[str(p.get("region_id") or "")].append(p)

            c_bboxes: list[list[float]] = []
            for r in c_regions:
                rid = r["id"]
                is_failed = rid in failed_set
                r_pts = pts_by_rid.get(rid, [])
                merged_file = MERGED_DIR / f"{rid}.json"
                if not r_pts and not merged_file.exists():
                    if is_failed:
                        failed_without_data.append({"id": rid, "name": r["name"], "country": cc})
                    continue

                q_file = QUARANTINE_DIR / f"{rid}.json"
                q_has_file = q_file.exists()
                q_count = 0
                if q_has_file:
                    try:
                        q_raw = json.loads(q_file.read_text(encoding="utf-8"))
                        q_list = q_raw if isinstance(q_raw, list) else q_raw.get("items", [])
                        q_count = len(q_list)
                    except Exception:
                        pass

                farm_cnt = sum(1 for p in r_pts if "farm_shop" in (p.get("categories") or []))
                prod_cnt = sum(1 for p in r_pts if "producer" in (p.get("categories") or []))
                v247_cnt = sum(1 for p in r_pts if p.get("is_24_7"))
                vending_cnt = sum(1 for p in r_pts if p.get("is_vending") or "vending" in (p.get("categories") or []))

                rs_entry: dict[str, Any] = {
                    "id": rid,
                    "name": r["name"],
                    "country": cc,
                    "bbox": r["bbox"],
                    "active": len(r_pts),
                    "farm_shop": farm_cnt,
                    "producer": prod_cnt,
                    "vending_247": v247_cnt,
                    "vending_total": vending_cnt,
                    "quarantine": q_count,
                    "quarantine_known": bool(q_has_file and not is_failed),
                    "excluded": excluded_counts_by_region.get(rid, 0),
                }
                if is_failed:
                    rs_entry["stale"] = True
                region_summaries.append(rs_entry)
                if r.get("bbox"):
                    c_bboxes.append(r["bbox"])
        else:
            raw_country_pts: list[dict[str, Any]] = []
            c_bboxes = []
            for r in c_regions:
                rid = r["id"]
                is_failed = rid in failed_set
                merged_file = MERGED_DIR / f"{rid}.json"
                if not merged_file.exists():
                    if is_failed:
                        failed_without_data.append({"id": rid, "name": r["name"], "country": cc})
                    continue
                raw = json.loads(merged_file.read_text(encoding="utf-8"))
                pts = raw if isinstance(raw, list) else raw.get("points", [])
                raw_country_pts.extend(pts)

                q_file = QUARANTINE_DIR / f"{rid}.json"
                q_has_file = q_file.exists()
                q_count = 0
                if q_has_file:
                    q_raw = json.loads(q_file.read_text(encoding="utf-8"))
                    q_list = q_raw if isinstance(q_raw, list) else q_raw.get("items", [])
                    q_count = len(q_list)

                farm_cnt = sum(1 for p in pts if "farm_shop" in (p.get("categories") or []))
                prod_cnt = sum(1 for p in pts if "producer" in (p.get("categories") or []))
                v247_cnt = sum(1 for p in pts if p.get("is_24_7"))
                vending_cnt = sum(1 for p in pts if p.get("is_vending") or "vending" in (p.get("categories") or []))

                rs_entry = {
                    "id": rid,
                    "name": r["name"],
                    "country": cc,
                    "bbox": r["bbox"],
                    "active": len(pts),
                    "farm_shop": farm_cnt,
                    "producer": prod_cnt,
                    "vending_247": v247_cnt,
                    "vending_total": vending_cnt,
                    "quarantine": q_count,
                    "quarantine_known": bool(q_has_file and not is_failed),
                    "excluded": excluded_counts_by_region.get(rid, 0),
                }
                if is_failed:
                    rs_entry["stale"] = True
                region_summaries.append(rs_entry)
                if r.get("bbox"):
                    c_bboxes.append(r["bbox"])

            c_pts = dedupe_points(raw_country_pts)
            if cc == "UA" and load_excluded_geo_zones():
                c_pts = [
                    pt for pt in c_pts
                    if not is_point_in_excluded_geo_zones(float(pt["lat"]), float(pt["lon"]), "UA")
                ]
            c_pts.sort(key=lambda p: (p.get("country", ""), p.get("region_id", ""), p.get("name", "")))

            if c_pts:
                should_write = True
                if shard_path.exists():
                    try:
                        prev_sp = json.loads(shard_path.read_text(encoding="utf-8"))
                        prev_pts = prev_sp.get("points", []) if isinstance(prev_sp, dict) else prev_sp
                        if json.dumps(prev_pts, ensure_ascii=False, separators=(",", ":")) == json.dumps(c_pts, ensure_ascii=False, separators=(",", ":")):
                            should_write = False
                    except Exception:
                        pass
                if should_write:
                    write_json(
                        shard_path,
                        {
                            "updated_at": updated_at,
                            "country": cc,
                            "count": len(c_pts),
                            "points": c_pts,
                        },
                        compact=True,
                    )
                    written_shards += 1

        if not c_pts:
            continue

        total_unique_points += len(c_pts)
        s_vals = [b[0] for b in c_bboxes] + [float(p["lat"]) for p in c_pts]
        w_vals = [b[1] for b in c_bboxes] + [float(p["lon"]) for p in c_pts]
        n_vals = [b[2] for b in c_bboxes] + [float(p["lat"]) for p in c_pts]
        e_vals = [b[3] for b in c_bboxes] + [float(p["lon"]) for p in c_pts]
        c_bbox = [
            round(min(s_vals), 4),
            round(min(w_vals), 4),
            round(max(n_vals), 4),
            round(max(e_vals), 4),
        ]
        country_summaries.append({
            "code": cc,
            "count": len(c_pts),
            "file": rel_file,
            "bbox": c_bbox,
        })

    if ALL_POINTS_FILE.exists():
        ALL_POINTS_FILE.unlink(missing_ok=True)

    index_payload: dict[str, Any] = {
        "updated_at": updated_at,
        "sharded": True,
        "total_unique_points": total_unique_points,
        "countries": country_summaries,
        "regions": region_summaries,
    }
    if failed_set:
        index_payload["failed_regions"] = sorted(failed_set)

    write_json(INDEX_FILE, index_payload, compact=False)

    lines = [
        "# RootFaro Data Report",
        "",
        f"- **Обновлено (UTC):** `{updated_at}`",
        f"- **Всего уникальных точек в базе:** **{total_unique_points}**",
    ]
    if failed_set:
        lines.append(f"- **⚠️ Не обновились в этом прогоне (оставлены прежние данные, если были):** `{', '.join(sorted(failed_set))}`")
    lines.extend([
        "",
        "| Регион | Страна | Активных | Фермы | Производства | Автоматы | Подтв. 24/7 | Карантин |",
        "| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for rs in region_summaries:
        if rs.get("stale"):
            reg_label = f"⚠️ {rs['name']} (`{rs['id']}`)"
            q_cell = f"~{rs['quarantine']} (устар.)" if rs["quarantine"] > 0 else "н/д (сбой)"
        elif not rs.get("quarantine_known", True):
            reg_label = f"{rs['name']} (`{rs['id']}`)"
            q_cell = "н/д"
        else:
            reg_label = f"{rs['name']} (`{rs['id']}`)"
            q_cell = str(rs["quarantine"])
        lines.append(
            f"| {reg_label} | {rs['country']} | **{rs['active']}** | "
            f"{rs['farm_shop']} | {rs['producer']} | {rs['vending_total']} | {rs['vending_247']} | {q_cell} |"
        )
    for fr in failed_without_data:
        lines.append(
            f"| ⚠️ {fr['name']} (`{fr['id']}`) | {fr['country']} | **н/д** | — | — | — | — | н/д (сбой) |"
        )

    if quarantine_reasons_by_region:
        scope_note = "только для выбранных регионов" if partial_run else "по итогам последнего прогона"
        lines.append("")
        lines.append(f"## Причины отсева (карантин — {scope_note})")
        total_reasons: Counter = Counter()
        for c in quarantine_reasons_by_region.values():
            total_reasons.update(c)
        for reason, cnt in total_reasons.most_common():
            lines.append(f"- `{reason}`: {cnt}")

    atomic_write_text(REPORT_FILE, "\n".join(lines) + "\n")
    return total_unique_points, written_shards


def _process_region_elements(
    region: dict[str, Any],
    elements: list[dict[str, Any]],
    exclude_ids: set[str],
    manual_points: list[dict[str, Any]],
    quarantine_reasons_by_region: dict[str, Counter],
    excluded_counts_by_region: dict[str, int],
    dry_run: bool,
    min_ratio_guard: float,
    force_save: bool = False,
) -> None:
    rid = region["id"]
    auto_points: list[dict[str, Any]] = []
    quarantine_items: list[dict[str, Any]] = []
    reasons: Counter = Counter()

    for el in elements:
        pt, q_reason = normalize_osm_element(el, region, exclude_ids)
        if q_reason:
            reasons[q_reason] += 1
            if pt is not None:
                quarantine_items.append(pt)
        elif pt is not None:
            auto_points.append(pt)

    auto_points = dedupe_points(auto_points)
    merged_points = merge_manual_for_region(auto_points, manual_points, region)

    old_file = AUTO_DIR / f"{rid}.json"
    if old_file.exists() and not force_save:
        old_raw = json.loads(old_file.read_text(encoding="utf-8"))
        old_pts = old_raw if isinstance(old_raw, list) else old_raw.get("points", [])
        if old_pts and len(auto_points) < len(old_pts) * min_ratio_guard:
            raw_feed_healthy = (
                len(auto_points) > 0
                and len(elements) >= len(old_pts) * 0.8
                and sum(reasons.values()) > 0
            )
            if raw_feed_healthy:
                print(
                    f"  [{rid}] Активных стало {len(auto_points)} вместо {len(old_pts)} из-за фильтров карантина "
                    f"(сырых объектов OSM: {len(elements)}) — принимаем обновлённую очищенную базу.",
                    flush=True,
                )
            else:
                quarantine_reasons_by_region[rid] = reasons
                excluded_counts_by_region[rid] = reasons.get("manual_blacklist", 0)
                print(
                    f"::warning::{rid}: получено {len(auto_points)} точек вместо {len(old_pts)} (сырых: {len(elements)}), "
                    f"оставлены прежние данные (карантин: {dict(reasons)})",
                    flush=True,
                )
                return

    if not dry_run:
        write_json(AUTO_DIR / f"{rid}.json", auto_points)
        write_json(MERGED_DIR / f"{rid}.json", merged_points)
        write_json(QUARANTINE_DIR / f"{rid}.json", quarantine_items)

    quarantine_reasons_by_region[rid] = reasons
    excluded_counts_by_region[rid] = reasons.get("manual_blacklist", 0)

    farm_cnt = sum(1 for p in merged_points if "farm_shop" in p["categories"])
    prod_cnt = sum(1 for p in merged_points if "producer" in p["categories"])
    v247_cnt = sum(1 for p in merged_points if p["is_24_7"])
    vend_cnt = sum(1 for p in merged_points if p.get("is_vending"))
    print(
        f"  [{rid}] Активных: {len(merged_points)} (фермы: {farm_cnt}, производства: {prod_cnt}, "
        f"автоматы: {vend_cnt}, подтв. 24/7: {v247_cnt}) | Карантин: {len(quarantine_items)} "
        f"{dict(reasons) if reasons else ''}",
        flush=True,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="RootFaro OSM Scraper v3.18")
    parser.add_argument("--region", default="", help="ID одного региона для точечного обновления")
    parser.add_argument("--country", default="", help="ISO-код страны или список через запятую (например, DE или NL,BE,LU)")
    parser.add_argument("--source", choices=("auto", "geofabrik", "overpass"), default="auto", help="Источник данных OSM")
    parser.add_argument("--max-regions", type=int, default=0, help="Ограничить прогон первыми N регионами (для отладки)")
    parser.add_argument("--no-prefetch", action="store_true", help="Отключить фоновую предзагрузку следующего PBF")
    parser.add_argument("--dry-run", action="store_true", help="Собрать и проверить без записи файлов на диск")
    parser.add_argument("--force-save", action="store_true", help="Сохранять регион даже при сильном сокращении числа точек")
    args = parser.parse_args()

    run_started = time.monotonic()
    all_regions = load_regions()
    target_rid = (args.region or "").strip()
    country_filters = {
        normalize_country_code(c, "cli")
        for c in re.split(r"[,\s;]+", (args.country or "").strip())
        if c.strip()
    }

    if target_rid:
        selected = [r for r in all_regions if r["id"] == target_rid]
        if not selected:
            print(f"Ошибка: регион '{target_rid}' не найден в regions.json", file=sys.stderr)
            sys.exit(1)
    else:
        selected = [r for r in all_regions if r["enabled"]]
        if country_filters:
            selected = [r for r in selected if r["country"] in country_filters]
            if not selected:
                print(f"Ошибка: активные регионы для стран {sorted(country_filters)} не найдены в regions.json", file=sys.stderr)
                sys.exit(1)

    if args.max_regions and args.max_regions > 0:
        selected = selected[: args.max_regions]

    exclude_ids = load_exclude_ids()
    manual_points = load_manual_points()
    if exclude_ids:
        print(f"Загружен чёрный список исключений (токенов: {len(exclude_ids)})", flush=True)
    if args.dry_run:
        print("Режим --dry-run: файлы на диск записываться не будут.", flush=True)

    use_geofabrik = False
    if args.source == "geofabrik":
        if not has_osmium_cli():
            sys.exit("Ошибка: выбран --source geofabrik, но утилита osmium не установлена в системе.")
        use_geofabrik = True
    elif args.source == "auto":
        use_geofabrik = has_osmium_cli()

    print(
        f"Источник OSM: {'Geofabrik (.osm.pbf + streaming osmium)' if use_geofabrik else 'Overpass API'} | "
        f"Регионов к сбору: {len(selected)}",
        flush=True,
    )

    quarantine_reasons_by_region: dict[str, Counter] = {}
    excluded_counts_by_region: dict[str, int] = {}
    failed: list[str] = []
    touched_countries: set[str] = set()
    done = 0

    overpass_fallback_regions: list[dict[str, Any]] = []

    if use_geofabrik:
        by_country: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for r in selected:
            by_country[r["country"]].append(r)

        enabled_count_by_country = Counter(r["country"] for r in all_regions if r["enabled"])
        geofabrik_tasks: list[tuple[str, str, list[dict[str, Any]]]] = []

        for cc, country_regions in by_country.items():
            sub_slugs = {GEOFABRIK_REGION_SLUGS.get(r["id"]) for r in country_regions}
            if len(sub_slugs) == 1 and None not in sub_slugs:
                slug = next(iter(sub_slugs))
            else:
                slug = GEOFABRIK_COUNTRY_SLUGS.get(cc)

            if not slug:
                print(f"  [!] Нет Geofabrik slug для страны {cc} — отправляем в Overpass fallback.", flush=True)
                overpass_fallback_regions.extend(country_regions)
                continue
            geofabrik_tasks.append((cc, slug, country_regions))

        enable_prefetch = (not args.no_prefetch) and len(geofabrik_tasks) > 1
        with tempfile.TemporaryDirectory(prefix="rootfaro_pbf_") as pbf_tmp_str:
            pbf_tmp = Path(pbf_tmp_str)
            with concurrent.futures.ThreadPoolExecutor(max_workers=1) as dl_pool:
                prefetched: dict[int, concurrent.futures.Future[Path]] = {}

                def _start_download(idx: int) -> concurrent.futures.Future[Path]:
                    _, t_slug, _ = geofabrik_tasks[idx]
                    dest = pbf_tmp / f"{idx:03d}_{t_slug.replace('/', '_')}.osm.pbf"
                    return dl_pool.submit(download_geofabrik_pbf, t_slug, dest)

                geofabrik_consec_fails = 0
                for idx, (cc, slug, country_regions) in enumerate(geofabrik_tasks):
                    print(
                        f"=== [Geofabrik {idx + 1}/{len(geofabrik_tasks)}] Страна {cc} (extract: {slug}, регионов: {len(country_regions)}) ===",
                        flush=True,
                    )
                    dl_fut = prefetched.pop(idx, None) or _start_download(idx)
                    try:
                        pbf_path = dl_fut.result()
                        geofabrik_consec_fails = 0
                    except Exception as exc:
                        print(f"  [!] Сбой загрузки Geofabrik для {cc} ({slug}): {exc}", flush=True)
                        if args.source == "auto":
                            print(f"  [fallback] Переключаем регионы {cc} на Overpass...", flush=True)
                            overpass_fallback_regions.extend(country_regions)
                        else:
                            failed.extend(r["id"] for r in country_regions)
                        if "404" not in str(exc):
                            geofabrik_consec_fails += 1
                        if geofabrik_consec_fails >= GEOFABRIK_CIRCUIT_BREAKER_THRESHOLD and (idx + 1) < len(geofabrik_tasks):
                            for pf in prefetched.values():
                                pf.cancel()
                            prefetched.clear()
                            remaining_tasks = geofabrik_tasks[idx + 1:]
                            if args.source == "auto":
                                print(
                                    f"  [circuit-breaker] Geofabrik недоступен ({geofabrik_consec_fails} страны подряд) — "
                                    f"переводим оставшиеся {len(remaining_tasks)} стран сразу на Overpass.",
                                    flush=True,
                                )
                                for _, _, rem_regions in remaining_tasks:
                                    overpass_fallback_regions.extend(rem_regions)
                            else:
                                print(
                                    f"  [circuit-breaker] Geofabrik недоступен ({geofabrik_consec_fails} страны подряд) — "
                                    f"пропускаем оставшиеся {len(remaining_tasks)} стран.",
                                    flush=True,
                                )
                                for _, _, rem_regions in remaining_tasks:
                                    failed.extend(r["id"] for r in rem_regions)
                            break
                        continue

                    # Overlap network download of next country while osmium processes the current PBF
                    next_idx = idx + 1
                    if enable_prefetch and next_idx < len(geofabrik_tasks) and next_idx not in prefetched:
                        if _has_enough_prefetch_space(pbf_tmp):
                            prefetched[next_idx] = _start_download(next_idx)

                    try:
                        elements = extract_elements_from_pbf(pbf_path, slug, unlink_input=True)
                    except Exception as exc:
                        pbf_path.unlink(missing_ok=True)
                        print(f"  [!] Сбой osmium для {cc} ({slug}): {exc}", flush=True)
                        if args.source == "auto":
                            print(f"  [fallback] Переключаем регионы {cc} на Overpass...", flush=True)
                            overpass_fallback_regions.extend(country_regions)
                        else:
                            failed.extend(r["id"] for r in country_regions)
                        continue

                    is_full_country = (len(country_regions) >= enabled_count_by_country[cc]) and not target_rid
                    assigned = assign_elements_to_regions(elements, country_regions, allow_edge_fallback=is_full_country)
                    for region in country_regions:
                        reg_els = assigned.get(region["id"], [])
                        _process_region_elements(
                            region=region,
                            elements=reg_els,
                            exclude_ids=exclude_ids,
                            manual_points=manual_points,
                            quarantine_reasons_by_region=quarantine_reasons_by_region,
                            excluded_counts_by_region=excluded_counts_by_region,
                            dry_run=args.dry_run,
                            min_ratio_guard=0.5,
                            force_save=args.force_save,
                        )
                        done += 1
                    touched_countries.add(cc)
    else:
        overpass_fallback_regions = list(selected)

    if overpass_fallback_regions:
        queue = [(r, 1) for r in overpass_fallback_regions]
        did_round2_pause = False

        while queue:
            region, round_no = queue.pop(0)
            if round_no == 2 and not did_round2_pause:
                did_round2_pause = True
                soonest = _soonest_mirror_wait_sec()
                pause_sec = min(OVERPASS_MAX_COOLDOWN_WAIT_SEC, max(15.0, soonest + 1.0)) if soonest > 0 else 15.0
                print(f"Пауза {pause_sec:.0f}с перед повторной попыткой неудавшихся регионов...", flush=True)
                time.sleep(pause_sec)

            rid = region["id"]
            print(
                f"=== [{done + 1}/{len(selected)}] Сбор Overpass (раунд {round_no}): {region['name']} ({rid}, страна: {region['country']}) ===",
                flush=True,
            )
            query = build_overpass_query(region)
            try:
                payload = fetch_overpass(query)
            except RuntimeError as exc:
                print(f"  [!] {rid}: {exc}", flush=True)
                if round_no == 1:
                    queue.append((region, 2))
                else:
                    failed.append(rid)
                continue

            done += 1
            elements = payload.get("elements") or []
            print(f"  Получено сырых объектов из OSM (внутри границ {region['country']}): {len(elements)}", flush=True)
            _process_region_elements(
                region=region,
                elements=elements,
                exclude_ids=exclude_ids,
                manual_points=manual_points,
                quarantine_reasons_by_region=quarantine_reasons_by_region,
                excluded_counts_by_region=excluded_counts_by_region,
                dry_run=args.dry_run,
                min_ratio_guard=0.5,
                force_save=args.force_save,
            )
            touched_countries.add(region["country"])
            if queue and queue[0][0]["id"] != rid:
                time.sleep(OVERPASS_INTER_REGION_DELAY_SEC)

    if failed:
        print(f"::warning::Не собраны регионы (оставлены прежние данные, если были): {', '.join(failed)}", flush=True)
    if selected and not done:
        sys.exit("Ни один регион не собран: источник OSM недоступен")

    if args.dry_run:
        print(f"\nРежим --dry-run завершён успешно за {time.monotonic() - run_started:.1f}с (файлы не изменялись).", flush=True)
        return

    enabled_total = sum(1 for r in all_regions if r["enabled"])
    partial = bool(target_rid or country_filters or (args.max_regions and 0 < args.max_regions < enabled_total))
    total_unique, written_shards = rebuild_global_outputs(
        all_regions,
        quarantine_reasons_by_region,
        excluded_counts_by_region,
        partial_run=partial,
        failed_regions=set(failed),
        touched_countries=touched_countries if partial else None,
    )
    elapsed = time.monotonic() - run_started
    print(
        f"\nГотово за {elapsed:.1f}с! Всего уникальных точек: {total_unique} "
        f"(обновлено шардов стран: {written_shards}). Отчёт сохранён в REPORT.md",
        flush=True,
    )


if __name__ == "__main__":
    main()
