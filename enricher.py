#!/usr/bin/env python3
"""
RootFaro Bot-Enricher (v1.6)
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
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

from scraper import PRODUCT_RULES

ROOT_DIR = Path(__file__).resolve().parent
DATA_DIR = ROOT_DIR / "data"
ALL_POINTS_FILE = DATA_DIR / "all_points.json"
COUNTRIES_DIR = DATA_DIR / "countries"
CACHE_FILE = DATA_DIR / "enriched_cache.json"
ENRICH_REPORT_FILE = DATA_DIR / "enrichment_report.json"
REPORT_FILE = ROOT_DIR / "REPORT.md"

USER_AGENT = "RootFaro-Bot/1.6 (+https://github.com/berloga-lab/rootfaro)"
MAX_HTML_BYTES = 350_000
MAX_REDIRECTS = 3
DEFAULT_TIMEOUT_SEC = 15
ALLOWED_PORTS = {None, 80, 443}
ORPHAN_PRUNE_DAYS = 90

# Differentiated cache TTL (hours) by status
CACHE_TTL_HOURS = {
    "ok": 30 * 24,               # 30 days for healthy sites
    "social_redirect": 30 * 24,  # 30 days for live sites redirecting to social media (link stays visible)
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

PAYMENT_SITE_RULES = {
    "card": [
        "ec-karte", "ec karte", "kartenzahlung", "girocard", "kreditkarte",
        "kontaktlos", "pinnen", "pinbetaling", "pinautomaat", "bancontact",
        "maestro", "mastercard", "visa",
    ],
    "cash": [
        "barzahlung", "bargeld", "nur bar", "contant", "cash only",
    ],
    "honesty_box": [
        "vertrauenskasse", "kasse des vertrauens", "honesty box",
        "geldkistje", "zelfbedieningskassa",
    ],
}

ORGANIC_KEYWORDS = (
    "bioland", "demeter", "naturland", "bio-hof", "biohof",
    "bio-zertifiziert", "ökologischer landbau", "biologisch", "skal",
    "eu-bio", "bio-siegel", "ekokeurmerk",
)

SELF_SERVICE_KEYWORDS = (
    "regiomat", "verkaufsautomat", "hofautomat", "milchautomat", "eierautomat",
    "selbstbedienung", "zelfbediening", "melktap", "milchtankstelle",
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
    r"(?<!innerhalb\s)(?<!binnen\s)(?<!within\s)"
    r"24\s*(?:stunden|std\.?|uur)\s*(?:am\s+tag\s+|per\s+dag\s+)?"
    r"(?:geöffnet|offen|open|geopend|erreichbar|zugänglich|verfügbar|täglich|dagelijks|automat|regiomat|selbstbedienung|zelfbediening)"
    r")",
    re.I,
)


def _compile_product_rules() -> list[tuple[re.Pattern[str], str, str]]:
    """Pre-compile PRODUCT_RULES once at import time for fast matching across large HTML pages."""
    compiled = []
    for keywords, l1, l2 in PRODUCT_RULES:
        parts = []
        for kw in keywords:
            esc = re.escape(kw.lower())
            if len(kw) <= 3:
                parts.append(rf"(?<![a-zäöüß]){esc}(?![a-zäöüß])")
            else:
                parts.append(esc)
        compiled.append((re.compile("|".join(parts)), l1, l2))
    return compiled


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


COMPILED_PRODUCT_RULES = _compile_product_rules()
COMPILED_PAYMENT_RULES = {
    pay_key: _compile_bounded_keywords(kws)
    for pay_key, kws in PAYMENT_SITE_RULES.items()
}
COMPILED_ORGANIC_RE = _compile_bounded_keywords(ORGANIC_KEYWORDS)
COMPILED_SELF_SERVICE_RE = re.compile("|".join(re.escape(kw) for kw in SELF_SERVICE_KEYWORDS), re.I)


class SSRFBlockedError(Exception):
    """Raised when a URL or redirect target violates SSRF / redirect safety rules."""


class SkipDomainRedirectError(Exception):
    """Raised when a live website redirects to a skipped social/aggregator domain (link stays visible)."""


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
        if should_skip_url(abs_url):
            raise SkipDomainRedirectError(abs_url)
        validate_public_url(abs_url, resolve_dns=True)
        return super().redirect_request(req, fp, code, msg, headers, abs_url)


# ================= OPENING HOURS EXTRACTION =================

# Full day names (unambiguous in any case)
FULL_DAY_TO_OSM = {
    "montag": "Mo", "montags": "Mo", "maandag": "Mo", "monday": "Mo", "lundi": "Mo",
    "dienstag": "Tu", "dienstags": "Tu", "dinsdag": "Tu", "tuesday": "Tu", "mardi": "Tu",
    "mittwoch": "We", "mittwochs": "We", "woensdag": "We", "wednesday": "We", "mercredi": "We",
    "donnerstag": "Th", "donnerstags": "Th", "donderdag": "Th", "thursday": "Th", "jeudi": "Th",
    "freitag": "Fr", "freitags": "Fr", "vrijdag": "Fr", "friday": "Fr", "vendredi": "Fr",
    "samstag": "Sa", "samstags": "Sa", "sonnabend": "Sa", "zaterdag": "Sa", "saturday": "Sa", "samedi": "Sa",
    "sonntag": "Su", "sonntags": "Su", "zondag": "Su", "sunday": "Su", "dimanche": "Su",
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
    rf"\s*[:.]?\s*"
    rf"(?P<times>{_ANY_TIME_RANGE}(?:\s*(?:,|&|und|en|and)\s*{_ANY_TIME_RANGE})?)",
    re.I,
)

HOURS_HEADING_RE = re.compile(
    r"(öffnungszeiten|oeffnungszeiten|openingstijden|opening\s+hours|horaires|ladenzeiten|verkaufszeiten|hofladenzeiten)",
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
    tokens = re.split(r"(\s*(?:[-–—]|bis|tot|to|/|&|,|\+|und|en|and)\s*)", days_raw.strip(), flags=re.I)
    out: list[str] = []
    for tok in tokens:
        t_clean = tok.strip().lower()
        if not t_clean:
            continue
        if t_clean in ALL_DAY_TO_OSM:
            out.append(ALL_DAY_TO_OSM[t_clean])
        elif t_clean in ("-", "–", "—", "bis", "tot", "to"):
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


def _scan_hours_in_text(segment: str) -> list[str]:
    found: list[str] = []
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
        entry = f"{days_norm} {times_norm}"
        if entry not in seen:
            seen.add(entry)
            found.append(entry)
        if len(found) >= 6:
            break
    return found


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


def extract_from_text(text: str, raw_html: str = "") -> dict[str, Any]:
    blob = " " + text.lower() + " "

    l1_found: list[str] = []
    l2_found: list[str] = []
    for regex, l1, l2 in COMPILED_PRODUCT_RULES:
        if regex.search(blob):
            if l1 not in l1_found:
                l1_found.append(l1)
            if l2 not in l2_found:
                l2_found.append(l2)

    payments_found: list[str] = []
    for pay_key, regex in COMPILED_PAYMENT_RULES.items():
        if _has_affirmative_match(regex, blob):
            payments_found.append(pay_key)

    organic = _has_affirmative_match(COMPILED_ORGANIC_RE, blob, exclude_after_re=ORGANIC_EXCLUDE_AFTER_RE)
    self_service = bool(COMPILED_SELF_SERVICE_RE.search(blob))
    is_24_7 = bool(SITE_247_RE.search(blob))
    opening_hours = extract_hours_from_text(text, raw_html)

    return {
        "products_l1": l1_found,
        "products_l2": l2_found,
        "payments": payments_found,
        "organic": organic,
        "self_service": self_service,
        "is_24_7": is_24_7,
        "opening_hours": opening_hours,
    }


def _looks_like_html_bytes(raw_bytes: bytes) -> bool:
    head = raw_bytes[:512].lstrip().lower()
    return any(marker in head for marker in (b"<!doctype", b"<html", b"<head", b"<body", b"<meta"))


def fetch_and_analyze(url: str, timeout_sec: int = DEFAULT_TIMEOUT_SEC) -> dict[str, Any]:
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
        return {
            "status": "dead",
            "error": str(exc),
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

            text = html_to_clean_text(raw_html)
            extracted = extract_from_text(text, raw_html)
            result: dict[str, Any] = {
                "status": "ok",
                "http_code": resp.status,
                "checked_at": utc_now_iso(),
                "extracted": extracted,
            }
            if truncated:
                result["truncated"] = True
            return result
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
    except ssl.SSLCertVerificationError as exc:
        return {
            "status": "ssl_error",
            "error": str(exc),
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
    if ext.get("self_service") and not p.get("self_service"):
        p["self_service"] = True
        changed = True

    # 4. Safe 24/7 propagation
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

        # Promote to 24/7 ONLY if:
        # - vending-only point without explicit restricted OSM hours, OR
        # - farm shop/producer whose website explicitly mentions a vending/self-service machine
        #   and does not have restricted self-service hours (avoids "24/7 online shop" false positives)
        can_promote_247 = (
            (is_vending_only and not has_restricted_raw and not has_restricted_self)
            or (not is_vending_only and bool(ext.get("self_service")) and not has_restricted_self)
        )

        if can_promote_247:
            if not p.get("is_24_7"):
                p["is_24_7"] = True
                changed = True
            if "vending_247" not in cats:
                cats.append("vending_247")
                p["categories"] = cats
                changed = True
            if ext.get("self_service") and not hours.get("self_service"):
                hours["self_service"] = "24/7"
                p["hours"] = hours
                changed = True

    # 5. Website opening hours (stored separately in hours.from_site when OSM hours are missing)
    site_hours = ext.get("opening_hours")
    if site_hours:
        hours = dict(p.get("hours") or {})
        if not hours.get("raw") and not hours.get("shop") and not hours.get("self_service"):
            if hours.get("from_site") != site_hours:
                hours["from_site"] = site_hours
                p["hours"] = hours
                changed = True

    return changed, newly_added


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
    parser = argparse.ArgumentParser(description="RootFaro Website Bot-Enricher v1.6")
    parser.add_argument("--limit", type=int, default=120, help="Максимум новых сайтов за один запуск")
    parser.add_argument("--workers", type=int, default=8, help="Количество потоков")
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_SEC, help="Таймаут HTTP-запроса (сек)")
    parser.add_argument("--country", default="", help="Фильтр по ISO-коду страны (например, DE)")
    parser.add_argument("--region", default="", help="Фильтр по region_id")
    parser.add_argument("--force", action="store_true", help="Игнорировать TTL кэша для выбранных сайтов")
    parser.add_argument("--dry-run", action="store_true", help="Проверить сайты без записи файлов на диск")
    args = parser.parse_args()

    if not ALL_POINTS_FILE.exists():
        print("Файл data/all_points.json не найден — пропускаем обогащение.")
        return

    payload = json.loads(ALL_POINTS_FILE.read_text(encoding="utf-8"))
    points = payload.get("points", []) if isinstance(payload, dict) else payload
    cache = load_cache()

    filter_country = args.country.strip().upper()
    filter_region = args.region.strip()
    active_urls: set[str] = set()
    url_priority: dict[str, int] = {}

    for p in points:
        url = (p.get("contacts") or {}).get("website")
        if url:
            active_urls.add(url)
        if not url or should_skip_url(url):
            continue
        if filter_country and str(p.get("country") or "").upper() != filter_country:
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

    total_queue = len(url_priority)
    to_fetch = [
        u for u, _ in sorted(url_priority.items(), key=lambda kv: kv[1], reverse=True)[: args.limit]
    ]
    remaining_queue = max(0, total_queue - len(to_fetch))

    print(
        f"=== RootFaro Bot-Enricher v1.6: в очереди {total_queue}, берём {len(to_fetch)}, "
        f"останется {remaining_queue} (всего в кэше: {len(cache)}) ===",
        flush=True,
    )
    if args.dry_run:
        print("Режим --dry-run: файлы на диск записываться не будут.", flush=True)

    checked_now = 0
    ok_now = 0
    social_now = 0
    dead_now = 0
    ssl_now = 0
    blocked_now = 0
    error_now = 0

    if to_fetch:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            future_map = {pool.submit(fetch_and_analyze, url, args.timeout): url for url in to_fetch}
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
                    new_fails = prev_fails + 1
                    res["fail_count"] = new_fails
                    res["dead_count"] = int(prev_entry.get("dead_count") or 0) + 1
                    if new_fails < HIDE_LINK_FAIL_THRESHOLD and prev_ext:
                        res["extracted"] = prev_ext
                    dead_now += 1
                elif st == "ssl_error":
                    new_fails = prev_fails + 1
                    res["fail_count"] = new_fails
                    res["dead_count"] = int(prev_entry.get("dead_count") or 0)
                    if new_fails < HIDE_LINK_FAIL_THRESHOLD and prev_ext:
                        res["extracted"] = prev_ext
                    ssl_now += 1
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
            f"  Проверено сейчас: {checked_now} (живых: {ok_now}, соцсети: {social_now}, не работают: {dead_now}, "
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
        contacts = p.get("contacts") or {}
        url = contacts.get("website")
        if not url or url not in cache:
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

        # True SSRF (internal IP / forbidden port / scheme): hide immediately
        if st == "blocked_ssrf":
            ssl_site_points.append({"id": p["id"], "name": p["name"], "url": url})
            contacts["website"] = None
            p["contacts"] = contacts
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

    updated_at_val = payload.get("updated_at") if isinstance(payload, dict) else utc_now_iso()
    if isinstance(payload, dict):
        payload["points"] = points
        save_json(ALL_POINTS_FILE, payload, compact=True)
    else:
        save_json(ALL_POINTS_FILE, points, compact=True)

    # Sync enriched data into per-country shards (data/countries/<cc>.json)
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
        f"- **Проверено сайтов за запуск:** {checked_now} из {total_queue} в очереди (живых: {ok_now}, соцсети: {social_now}, мёртвых: {dead_now}, битый SSL: {ssl_now}, SSRF-блок: {blocked_now}, временные ошибки: {error_now})",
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
