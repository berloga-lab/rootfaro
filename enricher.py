#!/usr/bin/env python3
"""
RootFaro Bot-Enricher (v1.14 — Full Europe)
- Visits farm/producer websites from data/all_points.json with strict SSL validation
- Best-effort SSRF protection (blocks private/loopback/link-local/reserved IPs, non-HTTP(S) schemes,
  non-standard ports, and caps redirects at 3 hops, validating every hop; DNS cached per run)
- Smart status-based cache TTL: ok=30d, dead=7d (60d after 3+ consecutive failures), ssl_error=7d,
  temporary error/timeout=12h; auto-prunes stale orphan URLs and writes compact cache JSON
- Pre-compiled product regexes + negation-aware payment & organic detection ("keine Kartenzahlung", "kein Bio")
- Context-aware opening hours extraction from Schema.org JSON-LD (openingHours & openingHoursSpecification)
  and page text (DE/NL/EN/FR) with false-positive protection against ambiguous tokens ("do", "sam", "dim")
- Separates website findings into `products_from_site`, `products_l1_from_site`, `payments_from_site`,
  and `hours.from_site`; safe `is_24_7` propagation that never overrides restricted farm shop hours
- CLI options: --limit, --workers, --timeout, --country, --region, --force, --dry-run
"""

from __future__ import annotations

import argparse
import concurrent.futures
import functools
import html as html_lib
import ipaddress
import json
import re
import socket
import ssl
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

from scraper import PICK_YOUR_OWN_RE, PRODUCT_RULES, clean_url, compile_product_rules, strip_redundant_generic_products

ROOT_DIR = Path(__file__).resolve().parent
DATA_DIR = ROOT_DIR / "data"
ALL_POINTS_FILE = DATA_DIR / "all_points.json"
COUNTRIES_DIR = DATA_DIR / "countries"
CACHE_FILE = DATA_DIR / "enriched_cache.json"
ENRICH_REPORT_FILE = DATA_DIR / "enrichment_report.json"
REPORT_FILE = ROOT_DIR / "REPORT.md"

USER_AGENT = "RootFaro-Bot/1.14 (+https://github.com/berloga-lab/rootfaro)"
MAX_HTML_BYTES = 350_000
MAX_REDIRECTS = 3
DEFAULT_TIMEOUT_SEC = 15
ALLOWED_PORTS = {None, 80, 443}
ORPHAN_PRUNE_DAYS = 90
EXTRACT_VERSION = 6  # Re-enriches older ok entries with clean-city/am-street/24x7-days/vending-hours/fish/parked-html/url-norm

# Differentiated cache TTL (hours) by status
CACHE_TTL_HOURS = {
    "ok": 30 * 24,               # 30 days for healthy sites
    "social_redirect": 30 * 24,  # 30 days for live sites redirecting to social media (link stays visible)
    "parked": 14 * 24,           # 14 days for parked/for-sale domains or generic directories (e.g. profiles.eco)
    "dead": 7 * 24,              # 7 days once confirmed dead (24h after 1st fail; 60d after 3+ fails)
    "ssl_error": 7 * 24,         # 7 days once confirmed broken SSL (24h after 1st fail)
    "error": 12,                 # 12 hours for transient timeouts / 5xx errors
    "blocked_ssrf": 30 * 24,     # 30 days for truly unsafe/internal URLs
}
HIDE_LINK_FAIL_THRESHOLD = 2     # Hide dead/SSL links only after 2 consecutive failures
FIRST_FAIL_RETRY_TTL_HOURS = 24  # Re-check 1st dead/SSL failure after 24h before hiding
DEAD_BACKOFF_THRESHOLD = 3
DEAD_BACKOFF_TTL_HOURS = 60 * 24

SKIP_DOMAINS = (
    "facebook.com", "instagram.com", "twitter.com", "x.com", "tiktok.com",
    "youtube.com", "linkedin.com", "maps.google.", "google.com/maps", "goo.gl",
    "wikipedia.org", "tripadvisor.", "yelp.",
)

# Domain brokers, parking services, and generic TLD profile directories (not real farm websites)
PARKED_DOMAINS = (
    "profiles.eco", "go.eco", "sedo.com", "sedoparking.com", "dan.com",
    "afternic.com", "hugedomains.com", "bodis.com", "parkingcrew.net",
    "domainmarket.com", "sav.com", "undeveloped.com", "above.com",
    "namebright.com", "epik.com", "domainagents.com",
)

PARKED_CONTENT_RE = re.compile(
    r"(?:"
    r"this\s+domain\s+(?:is\s+for\s+sale|is\s+parked|has\s+expired)|"
    r"buy\s+this\s+domain|domain\s+for\s+sale|"
    r"diese\s+domain\s+(?:steht\s+zum\s+verkauf|ist\s+geparkt|wurde\s+(?:erfolgreich\s+)?(?:reserviert|registriert))|"
    r"domain\s+(?:kaufen|zu\s+verkaufen)|"
    r"hier\s+entsteht\s+(?:in\s+kürze\s+)?(?:eine\s+neue|ein\s+neuer)\s+(?:internet|web)(?:präsenz|seite|site|auftritt)|"
    r"in\s+kürze\s+erwartet\s+sie\s+hier\s+eine\s+neue\s+(?:internet|web)(?:präsenz|seite|site)|"
    r"(?:website|webseite|homepage|internetpräsenz)\s+(?:ist\s+|befindet\s+sich\s+)?(?:im\s+aufbau|in\s+bearbeitung)|"
    r"(?:a\s+new\s+)?website\s+(?:will\s+be\s+|is\s+)?coming\s+soon|"
    r"apache2?\s+(?:ubuntu|debian)\s+default\s+page|welcome\s+to\s+nginx!|"
    r"profile\s+type\s*[-–]\s*businesses|\d+\s+\.eco\s+profiles?"
    r")",
    re.I,
)

PARKED_HTML_RE = re.compile(
    r"(?:in\s+kürze\s+erwartet\s+sie\s+hier\s+eine\s+neue\s+internetpräsenz|"
    r"a\s+new\s+website\s+will\s+be\s+coming\s+soon|"
    r"strato[\-_]?(?:park|placeholder|coming)|sedoparking|parkingcrew)",
    re.I,
)

PAYMENT_SITE_RULES = {
    "card": [
        "ec-karte", "ec karte", "kartenzahlung", "girocard", "kreditkarte",
        "kontaktlos", "pinnen", "pinbetaling", "pinautomaat", "bancontact",
        "maestro", "mastercard", "visa", "bancomat", "carta di credito", "carte bancaire", "karta płatnicza", "płatność kartą", "platba kartou", "kartou", "tarjeta", "multibanco", "dankort", "kortbetaling", "kortbetalning", "korttimaksu", "bankkártya", "karticom", "plačilo s kartico", "plata cu cardul", "оплата карткою", "оплата картой", "kaardimakse",
    ],
    "cash": [
        "barzahlung", "bargeld", "nur bar", "contant", "cash only", "munten", "muntgeld", "kleingeld", "münzen", "muenzen", "contanti", "espèces", "gotówka", "hotovost", "hotovosť", "efectivo", "dinheiro", "kontant", "kontanter", "käteinen", "készpénz", "gotovina", "numerar", "готівка", "наличные", "sularaha",
    ],
    "mobile": [
        "apple pay", "google pay", "g pay", "twint", "payconiq", "tikkie", "swish", "vipps", "mobilepay", "mb way", "bizum",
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
HTML_MOBILE_PAY_RE = re.compile(r'(?:alt|title|aria-label)\s*=\s*["\'][^"\']*(?:apple[\s\-_]?pay|google[\s\-_]?pay|g[\s\-_]?pay|twint|payconiq)[^"\']*["\']', re.I)

GMO_FREE_RE = re.compile(
    r"(?<![a-zäöüß])(?:ohne\s+gentechnik|gentechnikfrei|non[\s\-]?gmo|gmo[\s\-]?vrij|zonder\s+gmo|sans\s+ogm)(?![a-zäöüß])",
    re.I,
)
HTML_GMO_FREE_RE = re.compile(r"ohne[\s\-_]?gentechnik|gentechnikfrei", re.I)

SITE_TASTING_RE = re.compile(
    r"(?<![a-zäöüß])(?:proeverij(?:en)?|verkostung(?:en)?|weinprobe(?:n)?|bierprobe(?:n)?|dégustation(?:s)?|tasting(?:s)?)(?![a-zäöüß])",
    re.I,
)
SITE_TOURS_RE = re.compile(
    r"(?<![a-zäöüß])(?:rondleiding(?:en)?|hofführung(?:en)?|bauernhofführung(?:en)?|betriebsführung(?:en)?|weinbergsführung(?:en)?|farm\s+tours?|visite\s+de\s+la\s+ferme)(?![a-zäöüß])",
    re.I,
)
SITE_WORKSHOPS_RE = re.compile(
    r"(?<![a-zäöüß])(?:workshops?|bauernhofpädagogik|lernort\s+bauernhof|hofkurse?|kinderkurse?|kursangebote?)(?![a-zäöüß])",
    re.I,
)
DIRECTIONS_HINT_RE = re.compile(
    r"((?:gegenüber|tegenover|opposite)\s+(?:hausnummer|nr\.?|nummer|huisnummer)\s*\d+[a-zA-Z]?(?:[^.!?\n]{0,70})?)",
    re.I,
)

ORGANIC_KEYWORDS = (
    "bioland", "demeter", "naturland", "bio-hof", "biohof",
    "bio-zertifiziert", "ökologischer landbau", "biologisch", "skal",
    "eu-bio", "bio-siegel", "ekokeurmerk", "biodynamisch", "biologisch-dynamisch", "bio-dynamisch", "biologico", "biologica", "agriculture biologique", "ekologiczny", "ekologiczne", "biofarma", "ekologické",
)

SELF_SERVICE_KEYWORDS = (
    "regiomat", "verkaufsautomat", "hofautomat", "milchautomat", "eierautomat",
    "selbstbedienung", "zelfbediening", "melktap", "milchtankstelle", "distributeur automatique", "distributore automatico", "mlekomat", "jajkomat", "mlékomat", "mliekomat", "samoobsluha", "samoobsługa",
)

PREORDER_KEYWORDS = (
    "online bestellen", "bestel online", "vorbestellen", "vorbestellung",
    "afhaalcode", "abholcode", "abholfach", "abholstation",
    "click & collect", "click and collect",
)

# Negation cues immediately preceding a payment or organic keyword (clause-scoped window)
NEGATION_BEFORE_RE = re.compile(
    r"(?<![a-zäöüß])("
    r"kein|keine|keinen|keiner|keines|nicht|ohne|"
    r"no|not|without|"
    r"geen|niet|zonder|"
    r"pas\s+de|pas\s+d'|sans|aucun|aucune"
    r")(?![a-zäöüß])",
    re.I,
)

EXPLICIT_247_RE = re.compile(r"24\s*/\s*7|00:00\s*-\s*24:00", re.I)

# Context-aware 24/7 detection (avoids false positives like "innerhalb 24 Stunden liefern")
SITE_247_RE = re.compile(
    r"(?:"
    r"24\s*/\s*7|"
    r"rund\s+um\s+die\s+uhr|"
    r"24\s*(?:stunden|std\.?|uur|hours?)\s*(?:am\s+tag|per\s+dag|a\s+day)?\s*[,/·•&+\-]?\s*7\s*(?:tage|dagen|days?)|"
    r"(?<!innerhalb\s)(?<!binnen\s)(?<!within\s)"
    r"24\s*(?:stunden|std\.?|uur)\s*(?:am\s+tag\s+|per\s+dag\s+)?"
    r"(?:geöffnet|offen|open|geopend|erreichbar|zugänglich|verfügbar|täglich|dagelijks|automat|regiomat|selbstbedienung|zelfbediening)"
    r")",
    re.I,
)

VENDING_MACHINE_SITE_RE = re.compile(
    r"(?<![a-zäöüß])(?:regiomat|regiobox|verkaufsautomat|hofautomat|milchautomat|eierautomat|"
    r"flossomat|grillautomat|wurstautomat|frischeautomat|melktap|milchtankstelle)(?![a-zäöüß])",
    re.I,
)

VENDING_HOURS_CUE_RE = re.compile(
    r"(?<![a-zäöüß])(?:flossomat|regiomat|regiobox|verkaufsautomat|hofautomat|milchautomat|"
    r"eierautomat|automat|selbstbedienungs?[\-\s]?(?:point|hütte|laden|station|automat)?|"
    r"sb[\-\s]?(?:point|hütte|laden|station|automat)|zelfbediening\w*|melktap|milchtankstelle)(?![a-zäöüß])",
    re.I,
)





# Context words right after "biologisch" that mean biodegradable/waste rather than organic food
ORGANIC_EXCLUDE_AFTER_RE = re.compile(
    r"^\s*[-/]?\s*(?:"
    r"abbaubar\w*|abgebaut\w*|kompostierbar\w*|zersetz\w*|verpackung\w*|"
    r"reinig\w*|kläranlage\w*|klaeranlage\w*|abfall\w*|müll\w*|"
    r"afbreekba\w*|composteerba\w*|afval\w*|verpakking\w*|"
    r"degradable|biodegradable"
    r")(?![a-zäöüß])",
    re.I,
)


def _compile_bounded_keywords(keywords: tuple[str, ...] | list[str]) -> re.Pattern[str]:
    """Compile keywords with strict letter boundaries to prevent substring matches (e.g. skal in Skala, visa in Visagist)."""
    parts = []
    for kw in keywords:
        low = kw.lower()
        esc = re.escape(low)
        if low == "biologisch":
            parts.append(r"(?<![a-zäöüß])biologisch(?:e[nrs]?)?(?![a-zäöüß])")
        elif low in ("ec-karte", "ec karte", "kreditkarte", "girocard"):
            parts.append(rf"(?<![a-zäöüß]){esc}[ns]?(?![a-zäöüß])")
        elif low == "kontaktlos":
            parts.append(r"(?<![a-zäöüß])kontaktlos(?:e[nsr]?)?(?![a-zäöüß])")
        elif low == "bio-zertifiziert":
            parts.append(r"(?<![a-zäöüß])bio-zertifiziert(?:e[nrs]?)?(?![a-zäöüß])")
        else:
            parts.append(rf"(?<![a-zäöüß]){esc}(?![a-zäöüß])")
    return re.compile("|".join(parts), re.I)


COMPILED_PRODUCT_RULES = compile_product_rules()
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


def is_cache_fresh(entry: dict[str, Any], now: datetime | None = None) -> bool:
    checked_at = entry.get("checked_at")
    if not checked_at:
        return False
    if _is_legacy_social_redirect(entry):
        return False
    status = str(entry.get("status") or "error")
    if status == "ok" and int(entry.get("extract_version") or 1) < EXTRACT_VERSION:
        return False
    ttl_hours = CACHE_TTL_HOURS.get(status, 12)
    if status in ("dead", "ssl_error"):
        fc = _entry_fail_count(entry)
        if fc < HIDE_LINK_FAIL_THRESHOLD:
            ttl_hours = FIRST_FAIL_RETRY_TTL_HOURS
        elif status == "dead" and fc >= DEAD_BACKOFF_THRESHOLD:
            ttl_hours = DEAD_BACKOFF_TTL_HOURS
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


@functools.lru_cache(maxsize=512)
def _resolve_host_ips(host: str, port: int) -> tuple[str, ...]:
    infos = socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)
    return tuple(dict.fromkeys(sockaddr[0] for _, _, _, _, sockaddr in infos))


def validate_public_url(url: str, resolve_dns: bool = True) -> None:
    """
    Best-effort SSRF protection: validates scheme, host, port, and resolved IPs.
    (Note: urllib performs its own DNS lookup on connect, so DNS rebinding is not
    eliminated at socket level, which is acceptable for GitHub Actions CI runs.)
    """
    parsed = urllib.parse.urlparse(url)
    scheme = (parsed.scheme or "").lower()
    if scheme not in ("http", "https"):
        raise SSRFBlockedError(f"Запрещённая схема URL: {scheme}")

    if parsed.username or parsed.password:
        raise SSRFBlockedError("URL с учётными данными запрещён")

    host = (parsed.hostname or "").strip().lower().rstrip(".")
    if not host:
        raise SSRFBlockedError("Пустой хост в URL")

    if host in ("localhost", "localhost.localdomain") or host.endswith((".local", ".internal", ".localhost")):
        raise SSRFBlockedError(f"Внутренний хост запрещён: {host}")

    try:
        port = parsed.port
    except ValueError as exc:
        raise SSRFBlockedError(f"Некорректный порт: {exc}") from exc
    if port not in ALLOWED_PORTS:
        raise SSRFBlockedError(f"Нестандартный порт запрещён: {port}")

    # Direct IP literal check
    try:
        ipaddress.ip_address(host)
        if not is_public_ip(host):
            raise SSRFBlockedError(f"Внутренний IP запрещён: {host}")
        return
    except ValueError:
        pass

    if not resolve_dns:
        return

    resolved_port = port if port is not None else (443 if scheme == "https" else 80)
    ips = _resolve_host_ips(host, resolved_port)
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
        if should_skip_url(abs_url):
            raise SkipDomainRedirectError(abs_url)
        validate_public_url(abs_url, resolve_dns=True)
        return super().redirect_request(req, fp, code, msg, headers, abs_url)


# ================= OPENING HOURS EXTRACTION =================

# Full day names (unambiguous in any case)
FULL_DAY_TO_OSM = {
    "montag": "Mo", "montags": "Mo", "maandag": "Mo", "maandags": "Mo", "monday": "Mo", "lundi": "Mo", "lunedì": "Mo", "lunedi": "Mo", "poniedziałek": "Mo", "pondělí": "Mo", "pondelok": "Mo", "lunes": "Mo", "segunda-feira": "Mo", "mandag": "Mo", "måndag": "Mo", "maanantai": "Mo", "hétfő": "Mo", "ponedjeljak": "Mo", "ponedeljek": "Mo", "luni": "Mo", "понеділок": "Mo", "понедельник": "Mo", "esmaspäev": "Mo",
    "dienstag": "Tu", "dienstags": "Tu", "dinsdag": "Tu", "dinsdags": "Tu", "tuesday": "Tu", "mardi": "Tu", "martedì": "Tu", "martedi": "Tu", "wtorek": "Tu", "úterý": "Tu", "utorok": "Tu", "martes": "Tu", "terça-feira": "Tu", "tirsdag": "Tu", "tisdag": "Tu", "tiistai": "Tu", "kedd": "Tu", "utorak": "Tu", "torek": "Tu", "marți": "Tu", "вівторок": "Tu", "вторник": "Tu", "teisipäev": "Tu",
    "mittwoch": "We", "mittwochs": "We", "woensdag": "We", "woensdags": "We", "wednesday": "We", "mercredi": "We", "mercoledì": "We", "mercoledi": "We", "środa": "We", "středa": "We", "streda": "We", "miércoles": "We", "miercoles": "We", "quarta-feira": "We", "onsdag": "We", "keskiviikko": "We", "szerda": "We", "srijeda": "We", "sreda": "We", "miercuri": "We", "середа": "We", "среда": "We", "kolmapäev": "We",
    "donnerstag": "Th", "donnerstags": "Th", "donderdag": "Th", "donderdags": "Th", "thursday": "Th", "jeudi": "Th", "giovedì": "Th", "giovedi": "Th", "czwartek": "Th", "čtvrtek": "Th", "štvrtok": "Th", "jueves": "Th", "quinta-feira": "Th", "torsdag": "Th", "torstai": "Th", "csütörtök": "Th", "četvrtak": "Th", "četrtek": "Th", "joi": "Th", "четвер": "Th", "четверг": "Th", "neljapäev": "Th",
    "freitag": "Fr", "freitags": "Fr", "vrijdag": "Fr", "vrijdags": "Fr", "friday": "Fr", "vendredi": "Fr", "venerdì": "Fr", "venerdi": "Fr", "piątek": "Fr", "pátek": "Fr", "piatok": "Fr", "viernes": "Fr", "sexta-feira": "Fr", "fredag": "Fr", "perjantai": "Fr", "péntek": "Fr", "petak": "Fr", "petek": "Fr", "vineri": "Fr", "п'ятниця": "Fr", "пятница": "Fr", "reede": "Fr",
    "samstag": "Sa", "samstags": "Sa", "sonnabend": "Sa", "zaterdag": "Sa", "zaterdags": "Sa", "saturday": "Sa", "samedi": "Sa", "sabato": "Sa", "sobota": "Sa", "sábado": "Sa", "sabado": "Sa", "lørdag": "Sa", "lördag": "Sa", "lauantai": "Sa", "szombat": "Sa", "subota": "Sa", "sobota": "Sa", "sâmbătă": "Sa", "субота": "Sa", "суббота": "Sa", "laupäev": "Sa",
    "sonntag": "Su", "sonntags": "Su", "zondag": "Su", "zondags": "Su", "sunday": "Su", "dimanche": "Su", "domenica": "Su", "niedziela": "Su", "neděle": "Su", "nedeľa": "Su", "domingo": "Su", "søndag": "Su", "söndag": "Su", "sunnuntai": "Su", "vasárnap": "Su", "nedjelja": "Su", "nedelja": "Su", "duminică": "Su", "неділя": "Su", "воскресенье": "Su", "pühapäev": "Su",
    "feiertag": "PH", "feiertage": "PH", "feiertags": "PH", "feestdag": "PH", "feestdagen": "PH",
    "holiday": "PH", "holidays": "PH",
    "täglich": "Mo-Su", "taeglich": "Mo-Su", "dagelijks": "Mo-Su", "daily": "Mo-Su",
}

# Short abbreviations (require uppercase first letter when standalone to avoid "we do", "sam", "dim", "mar")
SHORT_DAY_TO_OSM = {
    "mo": "Mo", "ma": "Mo", "mon": "Mo", "lun": "Mo",
    "di": "Tu", "tu": "Tu", "tue": "Tu", "mar": "Tu",
    "mi": "We", "wo": "We", "we": "We", "wed": "We", "mer": "We",
    "do": "Th", "th": "Th", "thu": "Th", "jeu": "Th",
    "fr": "Fr", "vr": "Fr", "fri": "Fr", "ven": "Fr",
    "sa": "Sa", "za": "Sa", "sat": "Sa", "sam": "Sa",
    "so": "Su", "zo": "Su", "su": "Su", "sun": "Su", "dim": "Su",
    "ph": "PH",
}

ALL_DAY_TO_OSM = {**FULL_DAY_TO_OSM, **SHORT_DAY_TO_OSM}
AMBIGUOUS_LOWERCASE_SHORT = {
    "do", "sam", "dim", "mar", "mer", "lun", "ma", "sa", "so", "mo", "we", "fr", "di", "mi", "tu", "th", "vr", "za", "zo",
}

_DAY_ALT = "|".join(sorted(ALL_DAY_TO_OSM.keys(), key=len, reverse=True))
_TIME_POINT = r"\d{1,2}(?:[:.]\d{2})"
_TIME_RANGE = rf"{_TIME_POINT}\s*(?:[-–—]|bis|tot|to)\s*{_TIME_POINT}(?:\s*(?:uhr|uur|h))?"
_TIME_RANGE_SIMPLE = r"\d{1,2}\s*(?:[-–—]|bis|tot|to)\s*\d{1,2}\s*(?:uhr|uur)"
_ANY_TIME_RANGE = rf"(?:{_TIME_RANGE}|{_TIME_RANGE_SIMPLE})"

SITE_HOURS_RULE_RE = re.compile(
    rf"(?<![a-zäöüß])"
    rf"(?P<days>(?:{_DAY_ALT})(?:\s*(?:[-–—]|bis|tot|to|/|&|,|\+|und|en|and)\s*(?:{_DAY_ALT})){{0,4}})"
    rf"\s*[:,.]?\s*"
    rf"(?:(?:(?:geöffnet|geoeffnet|offen|geopend|open|ouvert)\s+)?(?:von|ab|van|vanaf|from|de)\s+)?"
    rf"(?P<times>{_ANY_TIME_RANGE}(?:(?:\s*(?:,|&|\+|/|und|en|and)\s*|\s+){_ANY_TIME_RANGE}){{0,2}})",
    re.I,
)

_MONTH_ALT = (
    r"januar|januari|january|janvier|februar|februari|february|février|"
    r"märz|maerz|maart|march|mars|april|avril|mai|mei|may|juni|june|juin|"
    r"juli|july|juillet|august|augustus|août|september|septembre|"
    r"oktober|october|octobre|november|novembre|dezember|december|décembre"
)

SEASONAL_WINDOW_RE = re.compile(
    rf"(?:(?:öffnungszeiten|openingstijden|opening\s+hours|geöffnet|geopend|open|saison)\s+)?"
    rf"(?:(?:von|vom|van|vanaf|ab|from)\s+)?"
    rf"(?P<m1>(?:\d{{1,2}}\.?\s+)?(?:{_MONTH_ALT}))"
    rf"\s*(?:bis|tot(?:\s+eind)?|t/m|to|[-–—])\s*"
    rf"(?P<m2>(?:\d{{1,2}}\.?\s+|eind\s+|ende\s+)?(?:{_MONTH_ALT}))",
    re.I,
)

HOURS_HEADING_RE = re.compile(
    r"(öffnungszeiten|oeffnungszeiten|openingstijden|opening\s+hours|horaires|ladenzeiten|verkaufszeiten|hofladenzeiten|orari|godziny\s+otwarcia|otevírací\s+doba|otváracie\s+hodiny|horario|horário|åbningstider|öppettider|åpningstider|aukioloajat|nyitvatartás|radno\s+vrijeme|delovni\s+čas|program|графік\s+роботи|години\s+роботи|время\s+работы|lahtiolekuajad|darba\s+laiks|darbo\s+laikas)",
    re.I,
)

DELIVERY_CONTEXT_BEFORE_RE = re.compile(
    r"(lieferung|lieferzeiten|versand|zustellung|delivery|bezorging|livraison)\s*[:\-–]?\s*$",
    re.I,
)

SCHEMA_DAY_MAP = {
    "monday": "Mo", "tuesday": "Tu", "wednesday": "We", "thursday": "Th",
    "friday": "Fr", "saturday": "Sa", "sunday": "Su", "publicholidays": "PH",
}
DAY_ORDER = ["Mo", "Tu", "We", "Th", "Fr", "Sa", "Su", "PH"]


def _is_ambiguous_day_match(days_raw: str) -> bool:
    """Reject lowercase ambiguous 2-3 letter tokens when standalone (e.g., English 'do', 'we', 'so')."""
    stripped = days_raw.strip()
    low = stripped.lower()
    if low in AMBIGUOUS_LOWERCASE_SHORT and stripped == low:
        return True
    return False


def _normalize_site_days(days_raw: str) -> str:
    tokens = re.split(r"(\s*(?:[-–—/,&+])\s*|\s+(?:bis|tot|to|und|en|and|a|do|i|e)\s+)", days_raw.strip(), flags=re.I)
    out: list[str] = []
    for tok in tokens:
        t_clean = tok.strip().lower()
        if not t_clean:
            continue
        if t_clean in ALL_DAY_TO_OSM:
            out.append(ALL_DAY_TO_OSM[t_clean])
        elif t_clean in ("-", "–", "—", "bis", "tot", "to", "do", "a"):
            out.append("-")
        else:
            out.append(",")
    joined = "".join(out)
    joined = re.sub(r",+", ",", joined).strip(",-")
    return joined


def _normalize_site_times(times_raw: str) -> str | None:
    pairs = re.findall(
        r"(\d{1,2})(?:[:.](\d{2}))?\s*(?:[-–—]|bis|tot|to)\s*(\d{1,2})(?:[:.](\d{2}))?",
        times_raw,
        flags=re.I,
    )
    if not pairs:
        return None
    norm_ranges = []
    for h1, m1, h2, m2 in pairs:
        ih1, im1 = int(h1), int(m1 or "0")
        ih2, im2 = int(h2), int(m2 or "0")
        if not (0 <= ih1 <= 24 and 0 <= im1 <= 59 and 0 <= ih2 <= 24 and 0 <= im2 <= 59):
            return None
        if ih1 == 0 and im1 == 0 and ih2 == 0 and im2 == 0:
            return None
        # Convert 00:00 end time to 24:00 (standard OSM format)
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
    blocks = re.findall(r'<script[^>]+type=["\']application/ld\+json["\'][^>]*>(.*?)</script>', raw_html, flags=re.I | re.S)
    for blk in blocks:
        try:
            obj = json.loads(blk.strip())
        except Exception:
            continue
        nodes = obj if isinstance(obj, list) else [obj]
        expanded: list[dict[str, Any]] = []
        for n in nodes:
            if isinstance(n, dict):
                if isinstance(n.get("@graph"), list):
                    expanded.extend([g for g in n["@graph"] if isinstance(g, dict)])
                else:
                    expanded.append(n)
        for node in expanded:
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


def _scan_hours_in_text(segment: str) -> list[str]:
    pairs: list[tuple[str, str]] = []
    seen: set[str] = set()
    for m in SITE_HOURS_RULE_RE.finditer(segment):
        days_raw = m.group("days")
        if _is_ambiguous_day_match(days_raw):
            continue
        before = segment[max(0, m.start() - 35): m.start()]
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


def extract_hours_from_text(text: str, raw_html: str = "") -> str | None:
    if raw_html:
        jld = extract_jsonld_hours(raw_html)
        if jld:
            return jld

    # Prefer matches inside a dedicated Opening Hours section when present
    for hm in HOURS_HEADING_RE.finditer(text):
        window = text[hm.end(): hm.end() + 450]
        scoped = _scan_hours_in_text(window)
        if scoped:
            return _join_rules_safely(scoped)

    # Fallback: scan full page text
    full_matches = _scan_hours_in_text(text)
    return _join_rules_safely(full_matches) if full_matches else None


def extract_self_service_hours(text: str) -> str | None:
    """Extract dedicated vending / self-service schedule near an automat/self-service heading."""
    for m in VENDING_HOURS_CUE_RE.finditer(text):
        win = text[m.end(): m.end() + 180]
        cut = re.search(r"(?<![a-zäöüß])(?:vorbestellung|vorbestellen|abholung|hofladen|ladenzeiten|wochenmärkte)(?![a-zäöüß])", win, re.I)
        if cut:
            win = win[: cut.start()]
        if SITE_247_RE.search(win):
            return "24/7"
        scoped = _scan_hours_in_text(win)
        if scoped:
            return _join_rules_safely(scoped)
    return None



# ================= PHONE, ADDRESS & SUBPAGE EXTRACTION =================

TEL_LINK_RE = re.compile(r'href\s*=\s*["\']tel:([^"\']+)["\']', re.I)
LABELED_PHONE_RE = re.compile(
    r"(?<![a-zäöüß])(?:tel\.?|telefon|telefonnummer|mobil|mobiltelefon|handy|fon|phone|tél\.?|gsm)"
    r"\s*[:.]?\s*"
    r"(\+?\d[\d\s./\-()]{5,22}\d)",
    re.I,
)
FAX_BEFORE_RE = re.compile(r"(?:tele)?fax\s*[:.]?\s*$", re.I)

ADDRESS_HEADING_RE = re.compile(
    r"(?<![a-zäöüß])(adresse|anschrift|standort|so\s+finden\s+sie\s+uns|kontakt|contact|hofladen|anfahrt|adres|bezoekadres)(?![a-zäöüß])",
    re.I,
)
AGENCY_OR_LEGAL_BEFORE_RE = re.compile(
    r"(webdesign|agentur|realisierung|umsetzung|erstellt\s+von|gestaltung|hoster|provider|"
    r"amtsgericht|registergericht|handelsregister|aufsichtsbehörde|datenschutzbeauftragte|"
    r"streitbeilegung|europäische\s+kommission|verbraucherschlichtungsstelle)",
    re.I,
)

# Common European street suffix/prefix patterns (DE / NL / BE / LU / AT / CH / FR)
_STREET_SUFFIX = (
    r"(?:straße|strasse|str\.|weg|gasse|platz|allee|ring|damm|ufer|berg|hof|heide|kamp|feld|bach|tal|winkel|bühl|rain|graben|steg|pfad|chaussee|"
    r"straat|laan|plein|dijk|kade|gracht|steeg|singel|dreef|pad|baan|steenweg|hoeve|veld|"
    r"gässli|matt|acher|halde|acker)"
)
_STREET_SUFFIX_CI = r"(?i:" + _STREET_SUFFIX + r")"
_STREET_PREFIX_CI = r"(?i:rue|avenue|av\.|boulevard|bd\.|chemin|route|allée|place|impasse|chaussée)"

_CITY_PREFIX = (
    r"(?:Bad|St\.?|Sankt|Sint|Den|De|Het|Nieuw|Oud|Saint|Sainte|Le|La|Les|"
    r"Groß|Gross|Klein|Alt|Neu|Ober|Unter|Nieder|Hohen|Schloss|Kloster|Burg|Markt)"
)
_CITY_CONN = (
    r"(?:am|an\s+der|an\s+dem|im|in\s+der|in|bei|ob\s+der|ob|op|"
    r"aan\s+de[nm]?|aan\s+het|aan|sur|de\s+la|de|den|der|van|le|la|les|vor|unter|auf)"
)
_CITY_PAT = (
    rf"(?:(?:{_CITY_PREFIX})\s+[A-ZÄÖÜ][A-Za-zÄÖÜäöüß\-']{{1,26}}|[A-ZÄÖÜ][A-Za-zÄÖÜäöüß\-']{{1,28}})"
    rf"(?:(?:\s*-\s*|\s+{_CITY_CONN}\s+)[A-ZÄÖÜ][A-Za-zÄÖÜäöüß\-']{{1,24}}){{0,2}}"
)
_RURAL_STREET_PRE = (
    r"(?:(?:Am|Im|An(?:\s+der|\s+dem)?|Auf(?:\s+de[mr])?|In(?:\s+der)?|"
    r"Zu[mr]|Bei(?:\s+der)?|Vor(?:\s+de[mr])?|Unter(?:\s+de[mr])?|Hinter(?:\s+de[mr])?)\s+)?"
)

STREET_ADDR_RE = re.compile(
    rf"(?P<street>"
    rf"(?:[A-ZÄÖÜ][A-Za-zÄÖÜäöüß.\-]{{1,32}}(?:[\s\-]+[A-Za-zÄÖÜäöüß.\-]{{1,24}}){{0,2}}(?:[\s\-]*{_STREET_SUFFIX_CI})"
    rf"|{_STREET_PREFIX_CI}\s+(?:(?:de\s+la|de\s+l'|des|du|de|d')\s*)?[A-ZÄÖÜ][A-Za-zÄÖÜäöüß.\-']{{1,32}}(?:[\s\-]+[A-Za-zÄÖÜäöüß.\-']{{1,20}}){{0,2}})"
    rf"\s+\d{{1,4}}(?:\s?[-/]\s?\d{{1,4}})?(?:\s?[a-zA-Z])?"
    rf")"
    rf"\s*[,\n;|·•]?\s*"
    rf"(?P<pc>(?:\d{{4}}\s?[A-Z]{{2}}|\d{{4,5}}))"
    rf"\s+"
    rf"(?P<city>{_CITY_PAT})",
    re.U,
)

LEADING_STREET_LABEL_RE = re.compile(
    r"^(?:kontakt|contact|adresse|anschrift|standort|anfahrt|impressum|bezoekadres|adres|besuch|besuchen|abholung|verkauf|filiale|geschlossen|geöffnet|openingstijden|öffnungszeiten)\s*[:.]?\s+",
    re.I,
)

# Rural Bauerschaft / hamlet address without street suffix (e.g. "Westrup 32, 59348 Lüdinghausen", "Am Esch 12, 48465 Samern")
RURAL_ADDR_RE = re.compile(
    rf"(?<![A-Za-zÄÖÜäöüß0-9\-])"
    rf"(?P<street>{_RURAL_STREET_PRE}[A-ZÄÖÜ][a-zäöüß\-]{{2,28}}(?:\s+(?:am|an|im|in|bei|auf|der|den|de|van)\s+[A-ZÄÖÜ][a-zäöüß\-]{{2,22}})?\s+\d{{1,4}}(?:\s?[a-zA-Z])?)"
    rf"\s*[,\n;|·•]?\s*"
    rf"(?P<pc>(?:\d{{4}}\s?[A-Z]{{2}}|\d{{4,5}}))"
    rf"\s+"
    rf"(?P<city>{_CITY_PAT})",
    re.U,
)

RURAL_STREET_STOP_RE = re.compile(
    r"^(?:tel|telefon|fax|mobil|e-?mail|website|uhr|montag|dienstag|mittwoch|donnerstag|freitag|samstag|sonntag|"
    r"januar|februar|märz|april|mai|juni|juli|august|september|oktober|november|dezember|"
    r"ab|bis|vom|zum|zur|der|die|das|und|oder|nur|mit|für|bei|nach|seit|über|unter|"
    r"gmbh|gbr|kg|ag|ohg|ug|ev|bv|nv|hof|hofladen|ferme|boerderij|kontakt|contact|adresse|adres|impressum|copyright)\b",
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
    "tel", "telefon", "fon", "phone", "tél", "gsm", "mobil", "handy", "fax",
    "mail", "e-mail", "email", "web", "http", "https", "www", "info", "home",
    "montag", "dienstag", "mittwoch", "donnerstag", "freitag", "samstag", "sonntag",
    "täglich", "geöffnet", "geschlossen", "öffnungszeiten", "impressum", "datenschutz",
    "kontakt", "contact", "besuch", "hofladen", "automat", "verkaufsautomat", "flossomat",
    "deutschland", "germany", "niederlande", "netherlands", "belgien", "österreich", "schweiz",
}


def _clean_phone_candidate(raw: str) -> str | None:
    s = urllib.parse.unquote(str(raw or "")).strip()
    s = re.sub(r"^tel:\s*", "", s, flags=re.I)
    s = re.sub(r"\(0\)", "", s)
    s = re.sub(r"[^\d+\s/\-()]", "", s).strip()
    digits = re.sub(r"\D", "", s)
    if not (7 <= len(digits) <= 15):
        return None
    if re.match(r"^\d{2}\.\d{2}\.\d{4}$", raw.strip()):
        return None
    if len(set(digits)) <= 2:
        return None
    s = re.sub(r"\s+", " ", s).strip(" -/")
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
    for node in _iter_jsonld_nodes(raw_html):
        tel = node.get("telephone")
        if isinstance(tel, list) and tel:
            tel = tel[0]
        if isinstance(tel, str):
            cleaned = _clean_phone_candidate(tel)
            if cleaned:
                return cleaned

    if raw_html:
        for m in TEL_LINK_RE.finditer(raw_html):
            before = raw_html[max(0, m.start() - 40): m.start()]
            if re.search(r"fax", before, re.I):
                continue
            cleaned = _clean_phone_candidate(m.group(1))
            if cleaned:
                return cleaned

    for m in LABELED_PHONE_RE.finditer(text):
        before = text[max(0, m.start() - 20): m.start()]
        if FAX_BEFORE_RE.search(before):
            continue
        cleaned = _clean_phone_candidate(m.group(1))
        if cleaned:
            return cleaned

    # 4. Fallback: clean unlabeled European phone right after an address, contact heading, or email
    unlabeled_re = re.compile(
        r"(?<!\d)("
        r"\+\d{2}\s?(?:\(0\)\s?)?\d{1,4}[\s./\-]\d{2,4}[\s./\-]?\d{2,6}"
        r"|0\d{2,4}\s?/\s?\d{4,8}"
        r"|0\d{2,3}-\d{6,8}"
        r"|06[\s\-]\d{8}"
        r"|01[567]\d[\s/\-]?\d{7,8}"
        r"|0\d{2,4}\s+\d{5,8}"
        r"|0\d{2,4}[\s/\-]\d{2,4}[\s\-]\d{2,4}(?:[\s\-]\d{1,4})?"
        r"|04\d{2}\s\d{2,3}\s\d{2,3}"
        r")(?!\d)"
    )
    windows: list[str] = []
    for hm in ADDRESS_HEADING_RE.finditer(text):
        windows.append(text[hm.end(): hm.end() + 300])
    for am in STREET_ADDR_RE.finditer(text):
        windows.append(text[am.end(): am.end() + 140])
    for rm in RURAL_ADDR_RE.finditer(text):
        windows.append(text[rm.end(): rm.end() + 140])
    for em in re.finditer(r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}", text):
        windows.append(text[max(0, em.start() - 80): em.end() + 140])
    for win in windows:
        for um in unlabeled_re.finditer(win):
            before = win[max(0, um.start() - 20): um.start()]
            if FAX_BEFORE_RE.search(before):
                continue
            cleaned = _clean_phone_candidate(um.group(1))
            if cleaned:
                return cleaned
    return None


def _postcode_matches_country(pc: str, country: str) -> bool:
    c = (country or "").upper()
    pc_clean = pc.strip().upper()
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
        return bool(re.fullmatch(r"(?:LV-)?\d{4}", pc_clean))
    if c == "RO":
        return bool(re.fullmatch(r"\d{6}", pc_clean))
    if c == "IS":
        return bool(re.fullmatch(r"\d{3}", pc_clean))
    return bool(re.fullmatch(r"(?:\d{4}\s?[A-Z]{2}|\d{2}-\d{3}|\d{3}\s?\d{2}|\d{4,6})", pc_clean))


def _trim_city_tail(city_raw: str) -> str:
    tokens = city_raw.strip().split()
    kept: list[str] = []
    for tok in tokens:
        if tok.lower().rstrip(".,:;") in CITY_STOPWORDS:
            break
        kept.append(tok.rstrip(".,:;"))
    return " ".join(kept).strip()


def _scan_rural_address_in_segment(segment: str, country: str = "") -> dict[str, str] | None:
    for m in RURAL_ADDR_RE.finditer(segment):
        before = segment[max(0, m.start() - 90): m.start()]
        if AGENCY_OR_LEGAL_BEFORE_RE.search(before):
            continue
        street = re.sub(r"\s+", " ", m.group("street")).strip(" ,;|")
        while True:
            trimmed = LEADING_STREET_LABEL_RE.sub("", street).strip()
            if trimmed == street:
                break
            street = trimmed
        if not street or len(street) < 5 or len(street) > 55:
            continue
        if RURAL_STREET_STOP_RE.search(street):
            continue
        pc = re.sub(r"\s+", " ", m.group("pc")).strip().upper()
        city = _trim_city_tail(m.group("city"))
        if not city or len(city) < 2 or len(city) > 45:
            continue
        if country and not _postcode_matches_country(pc, country):
            continue
        return {
            "street": street,
            "postcode": pc,
            "city": city,
            "formatted": f"{street}, {pc} {city}",
        }
    return None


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


def _scan_address_in_segment(segment: str, country: str = "") -> dict[str, str] | None:
    for m in STREET_ADDR_RE.finditer(segment):
        before = segment[max(0, m.start() - 90): m.start()]
        if AGENCY_OR_LEGAL_BEFORE_RE.search(before):
            continue
        street = re.sub(r"\s+", " ", m.group("street")).strip(" ,;|")
        while True:
            trimmed = LEADING_STREET_LABEL_RE.sub("", street).strip()
            if trimmed == street:
                break
            street = trimmed
        pc = re.sub(r"\s+", " ", m.group("pc")).strip().upper()
        city = _trim_city_tail(m.group("city"))
        if not street or len(street) < 5 or len(street) > 70:
            continue
        if not city or len(city) < 2 or len(city) > 45:
            continue
        if country and not _postcode_matches_country(pc, country):
            continue
        if re.match(r"^(?:tel|telefon|fax|mobil|e-?mail|website|uhr|montag|dienstag|mittwoch|donnerstag|freitag|samstag|sonntag)\b", street, re.I):
            continue
        return {
            "street": street,
            "postcode": pc,
            "city": city,
            "formatted": f"{street}, {pc} {city}",
        }
    return None


def extract_address_from_text(text: str, raw_html: str = "", country: str = "") -> dict[str, str] | None:
    for node in _iter_jsonld_nodes(raw_html):
        addr = node.get("address")
        if isinstance(addr, list) and addr:
            addr = addr[0]
        if isinstance(addr, dict):
            street = str(addr.get("streetAddress") or "").strip()
            pc = str(addr.get("postalCode") or "").strip()
            city = str(addr.get("addressLocality") or "").strip()
            if street and city and (not pc or not country or _postcode_matches_country(pc, country)):
                city_part = " ".join(x for x in (pc, city) if x)
                return {
                    "street": street,
                    "postcode": pc,
                    "city": city,
                    "formatted": f"{street}, {city_part}" if city_part else street,
                }

    for hm in ADDRESS_HEADING_RE.finditer(text):
        window = text[hm.end(): hm.end() + 350]
        found = _scan_address_in_segment(window, country=country) or _scan_rural_address_in_segment(window, country=country)
        if found:
            return found

    found = _scan_address_in_segment(text, country=country) or _scan_rural_address_in_segment(text, country=country)
    if found:
        return found
    # Fallback: reversed European footer format "48465 Samern · Am Esch 12"
    rev_re = re.compile(
        rf"(?<!\d)(?P<pc>(?:\d{{4}}\s?[A-Z]{{2}}|\d{{4,5}}))\s+(?P<city>{_CITY_PAT})\s*[·•,|/\-]\s*"
        rf"(?P<street>{_RURAL_STREET_PRE}[A-ZÄÖÜ][A-Za-zÄÖÜäöüß.\-]{{2,30}}\s+\d{{1,4}}(?:\s?[a-zA-Z])?)",
        re.U,
    )
    for m in rev_re.finditer(text):
        pc = re.sub(r"\s+", " ", m.group("pc")).strip().upper()
        if country and not _postcode_matches_country(pc, country):
            continue
        street = re.sub(r"\s+", " ", m.group("street")).strip(" ,;|·•")
        city = _trim_city_tail(m.group("city"))
        if street and city and not RURAL_STREET_STOP_RE.search(street):
            return {"street": street, "postcode": pc, "city": city, "formatted": f"{street}, {pc} {city}"}
    return None


HREF_LINK_RE = re.compile(r'<a\b[^>]*\bhref\s*=\s*["\']([^"\'#]+)["\'][^>]*>(.*?)</a>', re.I | re.S)
SUBPAGE_ASSET_EXT_RE = re.compile(r"\.(?:pdf|jpg|jpeg|png|webp|gif|svg|zip|mp4|mp3|doc|docx|xls|xlsx|ics)(?:\?|$)", re.I)

SUBPAGE_PRIORITY_PATTERNS: list[tuple[int, re.Pattern[str]]] = [
    (100, re.compile(r"(öffnungszeit|oeffnungszeit|openingstijd|opening[\s\-_]*hours|horaires)", re.I)),
    (85, re.compile(r"(hofladen|bauernladen|boerderijwinkel|ab[\s\-_]*hof|direktverkauf|verkauf|automat|regiomat)", re.I)),
    (75, re.compile(r"(kontakt|contact|anfahrt|standort|adresse|adres)", re.I)),
    (40, re.compile(r"(impressum|over[\s\-_]*ons|über[\s\-_]*uns|ueber[\s\-_]*uns)", re.I)),
]


def _same_site_host(base_host: str, cand_host: str) -> bool:
    b = base_host.lower().removeprefix("www.")
    c = cand_host.lower().removeprefix("www.")
    return bool(b and c and (b == c or c.endswith("." + b) or b.endswith("." + c)))


def find_contact_subpage_url(base_url: str, raw_html: str) -> str | None:
    """Pick at most 1 best same-domain subpage URL (opening hours / hofladen / contact / impressum)."""
    if not raw_html:
        return None
    base_parsed = urllib.parse.urlparse(base_url)
    base_host = (base_parsed.hostname or "").lower()
    base_norm = base_url.rstrip("/")

    best_score = 0
    best_url: str | None = None
    seen: set[str] = set()

    for m in HREF_LINK_RE.finditer(raw_html):
        raw_href = html_lib.unescape(m.group(1)).strip()
        if not raw_href or raw_href.startswith(("mailto:", "tel:", "javascript:", "data:")):
            continue
        abs_url = urllib.parse.urljoin(base_url, raw_href).split("#", 1)[0]
        if not abs_url or abs_url.rstrip("/") == base_norm or abs_url in seen:
            continue
        seen.add(abs_url)

        parsed = urllib.parse.urlparse(abs_url)
        if parsed.scheme.lower() not in ("http", "https"):
            continue
        if not _same_site_host(base_host, parsed.hostname or ""):
            continue
        if SUBPAGE_ASSET_EXT_RE.search(parsed.path or ""):
            continue
        if should_skip_url(abs_url):
            continue

        link_text = re.sub(r"<[^>]+>", " ", m.group(2))
        link_text = html_lib.unescape(link_text)
        haystack = f"{parsed.path} {link_text}"
        if re.search(r"(datenschutz|privacy|cookie|widerruf|agb|login|cart|warenkorb|checkout|wp-admin)", haystack, re.I):
            continue

        score = 0
        for pts, pat in SUBPAGE_PRIORITY_PATTERNS:
            if pat.search(haystack):
                score = max(score, pts)
        if score > best_score:
            best_score = score
            best_url = abs_url

    return best_url


def html_to_clean_text(raw_html: str) -> str:
    cleaned = re.sub(r"<(script|style|noscript|svg)[^>]*>.*?</\1>", " ", raw_html, flags=re.I | re.S)
    cleaned = re.sub(r"<[^>]+>", " ", cleaned)
    cleaned = html_lib.unescape(cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    return cleaned


def _has_affirmative_match(
    pattern: re.Pattern[str],
    blob: str,
    exclude_after_re: re.Pattern[str] | None = None,
) -> bool:
    """Return True if pattern matches without a negation cue before or excluded context right after."""
    for m in pattern.finditer(blob):
        before = blob[max(0, m.start() - 32): m.start()]
        before = re.split(r"[.!?\n;,]", before)[-1]
        if NEGATION_BEFORE_RE.search(before):
            continue
        if exclude_after_re is not None:
            after = blob[m.end(): m.end() + 32]
            if exclude_after_re.search(after):
                continue
        return True
    return False


def extract_from_text(text: str, raw_html: str = "", country: str = "") -> dict[str, Any]:
    blob = " " + text.lower() + " "

    l1_found: list[str] = []
    l2_found: list[str] = []
    for regex, l1, l2 in COMPILED_PRODUCT_RULES:
        if regex.search(blob):
            if l1 not in l1_found:
                l1_found.append(l1)
            if l2 not in l2_found:
                l2_found.append(l2)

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

    organic = _has_affirmative_match(COMPILED_ORGANIC_RE, blob, exclude_after_re=ORGANIC_EXCLUDE_AFTER_RE)
    gmo_free = bool(GMO_FREE_RE.search(blob) or (raw_html and HTML_GMO_FREE_RE.search(raw_html)))
    self_service = bool(COMPILED_SELF_SERVICE_RE.search(blob))
    pick_your_own = bool(PICK_YOUR_OWN_RE.search(blob))
    preorder = bool(COMPILED_PREORDER_RE.search(blob))
    tasting = bool(SITE_TASTING_RE.search(blob))
    tours = bool(SITE_TOURS_RE.search(blob))
    workshops = bool(SITE_WORKSHOPS_RE.search(blob))
    has_vending_machine = bool(VENDING_MACHINE_SITE_RE.search(blob))
    self_service_hours = extract_self_service_hours(text)
    is_24_7 = bool(SITE_247_RE.search(blob)) or (self_service_hours == "24/7")
    opening_hours = extract_hours_from_text(text, raw_html)
    seasonal_note = extract_seasonal_note(text)
    phone = extract_phone_from_text(text, raw_html)
    address = extract_address_from_text(text, raw_html, country=country)
    vacation_notice = extract_vacation_notice(text)
    dir_m = DIRECTIONS_HINT_RE.search(text)
    directions_hint = re.sub(r"\s+", " ", dir_m.group(1)).strip() if dir_m else None

    return {
        "products_l1": l1_found,
        "products_l2": l2_found,
        "payments": payments_found,
        "organic": organic,
        "gmo_free": gmo_free,
        "self_service": self_service,
        "pick_your_own": pick_your_own,
        "preorder": preorder,
        "tasting": tasting,
        "tours": tours,
        "workshops": workshops,
        "has_vending_machine": has_vending_machine,
        "is_24_7": is_24_7,
        "opening_hours": opening_hours,
        "self_service_hours": self_service_hours,
        "seasonal_note": seasonal_note,
        "phone": phone,
        "address": address,
        "vacation_notice": vacation_notice,
        "directions_hint": directions_hint,
    }


def _merge_extracted_dicts(primary: dict[str, Any], secondary: dict[str, Any]) -> dict[str, Any]:
    """Merge subpage findings into homepage findings without overwriting homepage hours/phone/address."""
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

    out["organic"] = bool(out.get("organic") or secondary.get("organic"))
    out["gmo_free"] = bool(out.get("gmo_free") or secondary.get("gmo_free"))
    out["self_service"] = bool(out.get("self_service") or secondary.get("self_service"))
    out["pick_your_own"] = bool(out.get("pick_your_own") or secondary.get("pick_your_own"))
    out["preorder"] = bool(out.get("preorder") or secondary.get("preorder"))
    out["tasting"] = bool(out.get("tasting") or secondary.get("tasting"))
    out["tours"] = bool(out.get("tours") or secondary.get("tours"))
    out["workshops"] = bool(out.get("workshops") or secondary.get("workshops"))
    out["has_vending_machine"] = bool(out.get("has_vending_machine") or secondary.get("has_vending_machine"))
    out["is_24_7"] = bool(out.get("is_24_7") or secondary.get("is_24_7"))

    if not out.get("opening_hours") and secondary.get("opening_hours"):
        out["opening_hours"] = secondary["opening_hours"]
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
    return out


def _looks_like_html_bytes(raw_bytes: bytes) -> bool:
    head = raw_bytes[:512].lstrip().lower()
    return any(marker in head for marker in (b"<!doctype", b"<html", b"<head", b"<body", b"<meta"))


def fetch_and_analyze(url: str, timeout_sec: int = DEFAULT_TIMEOUT_SEC, country: str = "") -> dict[str, Any]:
    if is_parked_domain(url):
        return {
            "status": "parked",
            "error": f"Парковочный домен или каталог: {url}",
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
        confirmed_nx = False
        try:
            _resolve_host_ips.cache_clear()
            time.sleep(1.5)
            validate_public_url(url, resolve_dns=True)
        except socket.gaierror:
            confirmed_nx = True
        except Exception:
            pass
        return {
            "status": "dead",
            "error": str(exc),
            "confirmed_fail": confirmed_nx,
            "checked_at": utc_now_iso(),
            "extracted": {},
        }

    ctx = ssl.create_default_context()
    opener = urllib.request.build_opener(
        urllib.request.HTTPSHandler(context=ctx),
        SafeRedirectHandler(),
    )

    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "text/html,application/xhtml+xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "de,nl,en;q=0.8",
        },
        method="GET",
    )
    try:
        with opener.open(req, timeout=timeout_sec) as resp:
            ctype = (resp.headers.get("Content-Type") or "").lower()
            if ctype and "text/html" not in ctype and "application/xhtml" not in ctype:
                return {
                    "status": "ok",
                    "http_code": resp.status,
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }
            raw_bytes = resp.read(MAX_HTML_BYTES)
            if not ctype and not _looks_like_html_bytes(raw_bytes):
                return {
                    "status": "ok",
                    "http_code": resp.status,
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }

            truncated = len(raw_bytes) == MAX_HTML_BYTES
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
            text = html_to_clean_text(raw_html)
            if (len(text) < 4000 and PARKED_CONTENT_RE.search(text)) or (
                len(text) < 400 and PARKED_HTML_RE.search(raw_html[:12000])
            ):
                return {
                    "status": "parked",
                    "error": "Обнаружена парковочная страница или заглушка (coming soon)",
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }
            extracted = extract_from_text(text, raw_html, country=country)

            # Follow at most 1 same-domain contact/hours/hofladen subpage if hours, phone, or address are missing
            subpage_used = None
            if not extracted.get("opening_hours") or not extracted.get("phone") or not extracted.get("address"):
                sub_url = find_contact_subpage_url(final_url, raw_html)
                if sub_url:
                    try:
                        validate_public_url(sub_url, resolve_dns=True)
                        sub_req = urllib.request.Request(
                            sub_url,
                            headers={
                                "User-Agent": USER_AGENT,
                                "Accept": "text/html,application/xhtml+xml;q=0.9,*/*;q=0.8",
                                "Accept-Language": "de,nl,en;q=0.8",
                            },
                            method="GET",
                        )
                        with opener.open(sub_req, timeout=min(timeout_sec, 10)) as sresp:
                            sctype = (sresp.headers.get("Content-Type") or "").lower()
                            if not sctype or "text/html" in sctype or "application/xhtml" in sctype:
                                sbytes = sresp.read(MAX_HTML_BYTES)
                                if sctype or _looks_like_html_bytes(sbytes):
                                    scharset = sresp.headers.get_content_charset() or "utf-8"
                                    try:
                                        shtml = sbytes.decode(scharset, errors="replace")
                                    except LookupError:
                                        shtml = sbytes.decode("utf-8", errors="replace")
                                    stext = html_to_clean_text(shtml)
                                    sub_ext = extract_from_text(stext, shtml, country=country)
                                    extracted = _merge_extracted_dicts(extracted, sub_ext)
                                    subpage_used = sub_url
                    except Exception:
                        pass

            result: dict[str, Any] = {
                "status": "ok",
                "http_code": resp.status,
                "checked_at": utc_now_iso(),
                "extract_version": EXTRACT_VERSION,
                "extracted": extracted,
            }
            if subpage_used:
                result["subpage"] = subpage_used
            if truncated:
                result["truncated"] = True
            return result
    except ParkedDomainError as exc:
        return {
            "status": "parked",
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
        status = "dead" if exc.code in (404, 410) else "error"
        return {
            "status": status,
            "http_code": exc.code,
            "error": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    except (urllib.error.URLError, socket.gaierror) as exc:
        if isinstance(getattr(exc, "reason", None), ssl.SSLError):
            return {
                "status": "ssl_error",
                "error": str(exc),
                "confirmed_fail": True,
                "checked_at": utc_now_iso(),
                "extracted": {},
            }
        reason_str = str(exc).lower()
        status = "dead" if ("name or service not known" in reason_str or "nodename nor servname" in reason_str or "getaddrinfo failed" in reason_str) else "error"
        return {
            "status": status,
            "error": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }
    except Exception as exc:
        return {
            "status": "error",
            "error": str(exc),
            "checked_at": utc_now_iso(),
            "extracted": {},
        }


def apply_enrichment_to_point(p: dict[str, Any], ext: dict[str, Any]) -> tuple[bool, int]:
    """
    Merge website-extracted data into a point while preserving provenance
    (`products_from_site`, `products_l1_from_site`, `payments_from_site`, `hours.from_site`)
    and preventing false 24/7 flags on daytime farm shops/producers.
    Returns (changed, newly_added_site_products_count).
    """
    changed = False
    newly_added = 0

    # 1. Products: keep confirmed OSM tags untouched, track website findings separately
    p_l1 = list(p.get("products_l1") or [])
    p_l1_from_site = list(p.get("products_l1_from_site") or [])
    p_l2 = list(p.get("products_l2") or [])
    confirmed_set = set(p.get("products_confirmed") or [])
    from_site = list(p.get("products_from_site") or [])

    for k in ext.get("products_l1") or []:
        if k not in p_l1:
            p_l1.append(k)
            if k not in p_l1_from_site:
                p_l1_from_site.append(k)
            changed = True

    for k in ext.get("products_l2") or []:
        if k not in confirmed_set and k not in from_site:
            from_site.append(k)
            changed = True
        if k not in p_l2:
            p_l2.append(k)
            newly_added += 1
            changed = True

    p_l2 = strip_redundant_generic_products(p_l2)
    p_l2_set = set(p_l2)
    from_site = [k for k in from_site if k in p_l2_set]

    p["products_l1"] = p_l1
    if p_l1_from_site:
        p["products_l1_from_site"] = p_l1_from_site
    p["products_l2"] = p_l2
    if from_site:
        p["products_from_site"] = from_site

    # 2. Payments (track site-derived payment methods separately as well)
    p_pays = list(p.get("payments") or [])
    pays_from_site = list(p.get("payments_from_site") or [])
    for pk in ext.get("payments") or []:
        if pk not in p_pays:
            p_pays.append(pk)
            if pk not in pays_from_site:
                pays_from_site.append(pk)
            changed = True
    p["payments"] = p_pays
    if pays_from_site:
        p["payments_from_site"] = pays_from_site

    # 3. Organic & self-service flags
    if ext.get("organic") and not p.get("organic"):
        p["organic"] = True
        changed = True
    if ext.get("gmo_free") and not p.get("gmo_free"):
        p["gmo_free"] = True
        changed = True
    if ext.get("self_service") and not p.get("self_service"):
        p["self_service"] = True
        changed = True
    if ext.get("pick_your_own") and not p.get("pick_your_own"):
        p["pick_your_own"] = True
        changed = True
    if ext.get("preorder") and not p.get("preorder"):
        p["preorder"] = True
        changed = True
    if ext.get("vacation_notice") and p.get("vacation_notice") != ext.get("vacation_notice"):
        p["vacation_notice"] = ext["vacation_notice"]
        changed = True
    if ext.get("directions_hint") and not p.get("directions_hint"):
        p["directions_hint"] = ext["directions_hint"]
        changed = True

    if ext.get("tasting") or ext.get("tours") or ext.get("workshops"):
        am = dict(p.get("amenities") or {})
        for am_k in ("tasting", "tours", "workshops"):
            if ext.get(am_k) and not am.get(am_k):
                am[am_k] = True
                changed = True
        p["amenities"] = am

    # 4. Safe 24/7 & vending hours propagation (decoupled: 24/7 never turns a regular farm shop into a vending machine)
    if ext.get("is_24_7"):
        if not p.get("site_mentions_24_7"):
            p["site_mentions_24_7"] = True
            changed = True

        cats = list(p.get("categories") or [])
        hours = dict(p.get("hours") or {})
        raw_h = str(hours.get("raw") or "").strip()
        self_h = str(hours.get("self_service") or "").strip()
        is_vending_only = ("farm_shop" not in cats and "producer" not in cats)

        has_restricted_raw = bool(raw_h) and not EXPLICIT_247_RE.search(raw_h)
        has_restricted_self = bool(self_h) and not EXPLICIT_247_RE.search(self_h)

        can_promote_247 = (
            (is_vending_only and not has_restricted_raw and not has_restricted_self)
            or (not is_vending_only and bool(ext.get("self_service")) and not has_restricted_self)
        )

        if can_promote_247:
            if not p.get("is_24_7"):
                p["is_24_7"] = True
                changed = True
            if ext.get("has_vending_machine") or p.get("is_vending"):
                if not p.get("is_vending"):
                    p["is_vending"] = True
                    changed = True
                if "vending" not in cats:
                    cats.append("vending")
                    p["categories"] = cats
                    changed = True
            if (ext.get("self_service") or ext.get("has_vending_machine")) and not hours.get("self_service"):
                hours["self_service"] = "24/7"
                hours["self_service_from_site"] = True
                p["hours"] = hours
                changed = True

    # 5. Website opening hours, separate vending/self-service hours & seasonal note
    site_self_hours = ext.get("self_service_hours")
    if site_self_hours:
        hours = dict(p.get("hours") or {})
        existing_shop = str(hours.get("shop") or hours.get("raw") or "").strip()
        if (not hours.get("self_service") or hours.get("self_service_from_site")) and site_self_hours != existing_shop:
            if hours.get("self_service") != site_self_hours:
                hours["self_service"] = site_self_hours
                hours["self_service_from_site"] = True
                p["hours"] = hours
                changed = True
            if ext.get("has_vending_machine") and not p.get("is_vending"):
                p["is_vending"] = True
                cats = list(p.get("categories") or [])
                if "vending" not in cats:
                    cats.append("vending")
                    p["categories"] = cats
                changed = True

    site_hours = ext.get("opening_hours")
    if site_hours:
        hours = dict(p.get("hours") or {})
        if not hours.get("raw") and not hours.get("shop"):
            if hours.get("from_site") != site_hours:
                hours["from_site"] = site_hours
                p["hours"] = hours
                changed = True

    seasonal_note = ext.get("seasonal_note")
    if seasonal_note:
        hours = dict(p.get("hours") or {})
        if hours.get("seasonal_note") != seasonal_note:
            hours["seasonal_note"] = seasonal_note
            p["hours"] = hours
            changed = True
        if not p.get("seasonal"):
            p["seasonal"] = True
            changed = True

    # 6. Website phone & address (fill when missing in OSM, or refresh previous from_site values)
    site_phone = ext.get("phone")
    if site_phone:
        contacts = dict(p.get("contacts") or {})
        if not contacts.get("phone") or contacts.get("phone_from_site"):
            if contacts.get("phone") != site_phone:
                contacts["phone"] = site_phone
                contacts["phone_from_site"] = True
                p["contacts"] = contacts
                changed = True

    site_addr = ext.get("address")
    if isinstance(site_addr, dict) and site_addr.get("formatted"):
        addr = dict(p.get("address") or {})
        if not addr.get("formatted") or addr.get("from_site"):
            if addr.get("formatted") != site_addr["formatted"] or addr.get("city") != site_addr.get("city"):
                addr["street"] = site_addr.get("street")
                addr["postcode"] = site_addr.get("postcode")
                addr["city"] = site_addr.get("city")
                addr["formatted"] = site_addr["formatted"]
                addr["from_site"] = True
                p["address"] = addr
                changed = True
        elif (
            not addr.get("postcode")
            or not addr.get("city")
            or not addr.get("street")
            or re.fullmatch(r"\d+[a-zA-Z]?(?:\s*[-/]\s*\d+[a-zA-Z]?)?", str(addr.get("street") or "").strip())
        ):
            cur_street = str(addr.get("street") or "").strip()
            is_num_only = bool(re.fullmatch(r"\d+[a-zA-Z]?(?:\s*[-/]\s*\d+[a-zA-Z]?)?", cur_street))
            street_val = site_addr.get("street") if (not cur_street or is_num_only) else cur_street
            new_pc = addr.get("postcode") or site_addr.get("postcode")
            new_city = addr.get("city") or site_addr.get("city")
            city_part = " ".join(x for x in (new_pc, new_city) if x)
            new_formatted = ", ".join(x for x in (street_val, city_part) if x) or site_addr["formatted"]
            if new_formatted != addr.get("formatted"):
                addr["street"] = street_val
                addr["postcode"] = new_pc
                addr["city"] = new_city
                addr["formatted"] = new_formatted
                addr["from_site"] = True
                p["address"] = addr
                changed = True

    # 7. Keep data_quality score consistent with enriched fields
    if recompute_data_quality(p):
        changed = True

    return changed, newly_added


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
    )
    has_contact = bool(contacts_obj.get("website") or contacts_obj.get("phone"))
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


def save_json(path: Path, data: Any, compact: bool = False) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if compact:
        text = json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n"
    else:
        text = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    path.write_text(text, encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description="RootFaro Website Bot-Enricher v1.14")
    parser.add_argument("--limit", type=int, default=120, help="Максимум новых сайтов за один запуск")
    parser.add_argument("--workers", type=int, default=12, help="Количество потоков")
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_SEC, help="Таймаут HTTP-запроса (сек)")
    parser.add_argument("--country", default="", help="Фильтр по ISO-коду страны (например, DE)")
    parser.add_argument("--region", default="", help="Фильтр по region_id")
    parser.add_argument("--force", action="store_true", help="Игнорировать TTL кэша для выбранных сайтов")
    parser.add_argument("--dry-run", action="store_true", help="Проверить сайты без записи файлов на диск")
    args = parser.parse_args()

    points: list[dict[str, Any]] = []
    updated_at_val = utc_now_iso()
    shard_files = sorted(COUNTRIES_DIR.glob("*.json")) if COUNTRIES_DIR.exists() else []
    if shard_files:
        for sf in shard_files:
            try:
                sp = json.loads(sf.read_text(encoding="utf-8"))
                pts = sp.get("points", []) if isinstance(sp, dict) else sp
                points.extend(pts)
                if isinstance(sp, dict) and sp.get("updated_at"):
                    updated_at_val = sp["updated_at"]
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

    filter_countries = {
        c.strip().upper()
        for c in re.split(r"[,\s;]+", (args.country or "").strip())
        if c.strip()
    }
    filter_region = args.region.strip()
    active_urls: set[str] = set()
    url_priority: dict[str, int] = {}
    url_country: dict[str, str] = {}

    for p in points:
        normalize_point_hygiene(p)
        url = (p.get("contacts") or {}).get("website")
        if url:
            active_urls.add(url)
        if not url or should_skip_url(url):
            continue
        if filter_countries and str(p.get("country") or "").upper() not in filter_countries:
            continue
        if filter_region and str(p.get("region_id") or "") != filter_region:
            continue
        if not args.force and url in cache and is_cache_fresh(cache[url]):
            continue

        prio = 0
        if str(p.get("source") or "").startswith("manual"):
            prio += 20
        if not p.get("products_l2"):
            prio += 10
        if not (p.get("hours") or {}).get("raw"):
            prio += 6
        if not p.get("payments"):
            prio += 5
        # Lower priority for repeatedly dead sites
        prev_dead = int((cache.get(url) or {}).get("dead_count") or 0)
        if prev_dead >= DEAD_BACKOFF_THRESHOLD:
            prio -= 10

        if url not in url_priority or prio > url_priority[url]:
            url_priority[url] = prio
        if url not in url_country and p.get("country"):
            url_country[url] = str(p.get("country") or "").upper()

    total_queue = len(url_priority)
    to_fetch = [
        u for u, _ in sorted(url_priority.items(), key=lambda kv: kv[1], reverse=True)[: args.limit]
    ]
    remaining_queue = max(0, total_queue - len(to_fetch))

    print(
        f"=== RootFaro Bot-Enricher v1.14: в очереди {total_queue}, берём {len(to_fetch)}, "
        f"останется {remaining_queue} (всего в кэше: {len(cache)}) ===",
        flush=True,
    )
    if args.dry_run:
        print("Режим --dry-run: файлы на диск записываться не будут.", flush=True)

    checked_now = 0
    ok_now = 0
    social_now = 0
    parked_now = 0
    dead_now = 0
    ssl_now = 0
    blocked_now = 0
    error_now = 0

    if to_fetch:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            future_map = {pool.submit(fetch_and_analyze, url, args.timeout, url_country.get(url, "")): url for url in to_fetch}
            for fut in concurrent.futures.as_completed(future_map):
                url = future_map[fut]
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

                if st == "ok":
                    res["fail_count"] = 0
                    res["dead_count"] = 0
                    ok_now += 1
                elif st == "social_redirect":
                    res["fail_count"] = 0
                    res["dead_count"] = 0
                    if not res.get("extracted") and prev_ext:
                        res["extracted"] = prev_ext
                    social_now += 1
                elif st == "dead":
                    step = HIDE_LINK_FAIL_THRESHOLD if res.get("confirmed_fail") else 1
                    new_fails = max(prev_fails + 1, step)
                    res["fail_count"] = new_fails
                    res["dead_count"] = int(prev_entry.get("dead_count") or 0) + 1
                    if new_fails < HIDE_LINK_FAIL_THRESHOLD and prev_ext:
                        res["extracted"] = prev_ext
                    dead_now += 1
                elif st == "ssl_error":
                    step = HIDE_LINK_FAIL_THRESHOLD if res.get("confirmed_fail") else 1
                    new_fails = max(prev_fails + 1, step)
                    res["fail_count"] = new_fails
                    res["dead_count"] = int(prev_entry.get("dead_count") or 0)
                    if new_fails < HIDE_LINK_FAIL_THRESHOLD and prev_ext:
                        res["extracted"] = prev_ext
                    ssl_now += 1
                elif st == "parked":
                    res["fail_count"] = prev_fails + 1
                    parked_now += 1
                elif st == "blocked_ssrf":
                    res["fail_count"] = prev_fails + 1
                    blocked_now += 1
                else:
                    # Transient timeout / 5xx error: keep previous extracted data & failure counters intact
                    res["fail_count"] = prev_fails
                    res["dead_count"] = int(prev_entry.get("dead_count") or 0)
                    if not res.get("extracted") and prev_ext:
                        res["extracted"] = prev_ext
                    error_now += 1

                cache[url] = res
                checked_now += 1

        pruned = prune_cache(cache, active_urls)
        if not args.dry_run:
            save_json(CACHE_FILE, cache, compact=True)
        print(
            f"  Проверено сейчас: {checked_now} (живых: {ok_now}, соцсети: {social_now}, парковка: {parked_now}, не работают: {dead_now}, "
            f"битый SSL: {ssl_now}, заблокировано SSRF: {blocked_now}, временные ошибки: {error_now}"
            + (f", очищено старых из кэша: {pruned}" if pruned else "")
            + ")",
            flush=True,
        )

    enriched_points_count = 0
    newly_added_products = 0
    dead_site_points: list[dict[str, str]] = []
    ssl_site_points: list[dict[str, str]] = []
    pending_recheck_points = 0

    for p in points:
        normalize_point_hygiene(p)
        contacts = p.get("contacts") or {}
        url = contacts.get("website")
        if not url or url not in cache:
            recompute_data_quality(p)
            continue
        c = cache[url]
        st = c.get("status")

        # Keep links that redirect to social media (including legacy cache entries before v1.6)
        if st == "social_redirect" or _is_legacy_social_redirect(c):
            ext = c.get("extracted") or {}
            if ext:
                changed, added_cnt = apply_enrichment_to_point(p, ext)
                newly_added_products += added_cnt
                if changed:
                    enriched_points_count += 1
            continue

        # Parked / domain-broker / directory page (e.g. profiles.eco): hide link
        if st == "parked":
            dead_site_points.append({"id": p["id"], "name": p["name"], "url": url})
            contacts["website"] = None
            p["contacts"] = contacts
            recompute_data_quality(p)
            continue

        # True SSRF (internal IP / forbidden port / scheme): hide immediately
        if st == "blocked_ssrf":
            ssl_site_points.append({"id": p["id"], "name": p["name"], "url": url})
            contacts["website"] = None
            p["contacts"] = contacts
            recompute_data_quality(p)
            continue

        # Dead / broken SSL: hide only after HIDE_LINK_FAIL_THRESHOLD consecutive failures
        if st in ("dead", "ssl_error"):
            fc = _entry_fail_count(c)
            if fc >= HIDE_LINK_FAIL_THRESHOLD:
                if st == "dead":
                    dead_site_points.append({"id": p["id"], "name": p["name"], "url": url})
                else:
                    ssl_site_points.append({"id": p["id"], "name": p["name"], "url": url})
                contacts["website"] = None
                p["contacts"] = contacts
                recompute_data_quality(p)
                continue
            pending_recheck_points += 1
            ext = c.get("extracted") or {}
            if ext:
                changed, added_cnt = apply_enrichment_to_point(p, ext)
                newly_added_products += added_cnt
                if changed:
                    enriched_points_count += 1
            continue

        # Transient error: preserve link AND apply previously cached extracted data if any
        if st == "error":
            ext = c.get("extracted") or {}
            if ext:
                changed, added_cnt = apply_enrichment_to_point(p, ext)
                newly_added_products += added_cnt
                if changed:
                    enriched_points_count += 1
            continue

        if st != "ok":
            continue

        ext = c.get("extracted") or {}
        changed, added_cnt = apply_enrichment_to_point(p, ext)
        newly_added_products += added_cnt
        if changed:
            enriched_points_count += 1

    if args.dry_run:
        print(
            f"[dry-run] Обогащено карточек: {enriched_points_count} (+{newly_added_products} тегов продуктов). "
            f"Битых ссылок: мёртвых={len(dead_site_points)}, SSL/SSRF={len(ssl_site_points)}.",
            flush=True,
        )
        return

    # Save enriched points directly to per-country shards (data/countries/<cc>.json) — no monolithic all_points.json
    by_country: dict[str, list[dict[str, Any]]] = {}
    for p in points:
        cc = str(p.get("country") or "").upper()
        if cc:
            by_country.setdefault(cc, []).append(p)
    if by_country:
        COUNTRIES_DIR.mkdir(parents=True, exist_ok=True)
        for cc, c_pts in by_country.items():
            save_json(
                COUNTRIES_DIR / f"{cc.lower()}.json",
                {
                    "updated_at": updated_at_val or utc_now_iso(),
                    "country": cc,
                    "count": len(c_pts),
                    "points": c_pts,
                },
                compact=True,
            )

    report_data = {
        "updated_at": utc_now_iso(),
        "queue_total": total_queue,
        "queue_remaining": remaining_queue,
        "checked_this_run": checked_now,
        "ok_this_run": ok_now,
        "social_redirect_this_run": social_now,
        "parked_this_run": parked_now,
        "dead_this_run": dead_now,
        "ssl_error_this_run": ssl_now,
        "blocked_ssrf_this_run": blocked_now,
        "error_this_run": error_now,
        "total_cached_sites": len(cache),
        "enriched_points": enriched_points_count,
        "added_product_tags": newly_added_products,
        "dead_sites_total": len(dead_site_points),
        "ssl_sites_total": len(ssl_site_points),
        "pending_recheck_total": pending_recheck_points,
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
        f"- **Проверено сайтов за запуск:** {checked_now} из {total_queue} в очереди (живых: {ok_now}, соцсети: {social_now}, парковка: {parked_now}, мёртвых: {dead_now}, битый SSL: {ssl_now}, SSRF-блок: {blocked_now}, временные ошибки: {error_now})",
        f"- **Всего в кэше бота:** {len(cache)} сайтов",
        f"- **Дополнено карточек данными с сайтов:** **{enriched_points_count}** (+{newly_added_products} тегов продуктов)",
        f"- **Скрыто проблемных ссылок (мёртвых / битый SSL):** {len(dead_site_points)} / {len(ssl_site_points)}",
    ]
    REPORT_FILE.write_text(rep.rstrip() + "\n" + "\n".join(extra) + "\n", encoding="utf-8")

    print(
        f"Готово! Обогащено карточек: {enriched_points_count} (+{newly_added_products} тегов продуктов). "
        f"Скрыто битых ссылок: мёртвых={len(dead_site_points)}, SSL/SSRF={len(ssl_site_points)}.",
        flush=True,
    )


if __name__ == "__main__":
    main()
