#!/usr/bin/env python3
"""
RootFaro Bot-Enricher (v1.3)
- Visits farm/producer websites from data/all_points.json with strict SSL validation
- SSRF protection: blocks private/loopback/link-local/reserved IPs, non-HTTP(S) schemes, non-standard ports, and caps redirects at 3 hops (validating every hop)
- Smart status-based cache TTL: ok=30d, dead/ssl_error=7d, temporary error/timeout=12h
- Separates website-extracted products into `products_from_site` (never falsely equates them to confirmed OSM tags)
- Safely propagates `is_24_7` signal when it does not conflict with explicit restricted OSM opening hours
- Hides dead and broken-SSL links so mobile users never hit browser warning screens
"""

from __future__ import annotations

import argparse
import concurrent.futures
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
CACHE_FILE = DATA_DIR / "enriched_cache.json"
ENRICH_REPORT_FILE = DATA_DIR / "enrichment_report.json"
REPORT_FILE = ROOT_DIR / "REPORT.md"

USER_AGENT = "RootFaro-Bot/1.3 (+https://github.com/berloga-lab/rootfaro)"
MAX_HTML_BYTES = 350_000
MAX_REDIRECTS = 3
ALLOWED_PORTS = {None, 80, 443}

# Differentiated cache TTL (hours) by status
CACHE_TTL_HOURS = {
    "ok": 30 * 24,            # 30 days for healthy sites
    "dead": 7 * 24,           # 7 days in case domain/page comes back
    "ssl_error": 7 * 24,      # 7 days in case SSL certificate is renewed
    "error": 12,              # 12 hours for transient timeouts / 5xx errors
    "blocked_ssrf": 30 * 24,  # 30 days for unsafe/internal URLs
}

SKIP_DOMAINS = (
    "facebook.com", "instagram.com", "twitter.com", "x.com", "tiktok.com",
    "youtube.com", "linkedin.com", "google.com", "maps.google.", "goo.gl",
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
    "selbstbedienung", "zelfbediening", "melktap", "24/7", "rund um die uhr",
)

EXPLICIT_247_RE = re.compile(r"24\s*/\s*7|00:00\s*-\s*24:00", re.I)


class SSRFBlockedError(Exception):
    """Raised when a URL or redirect target violates SSRF / redirect safety rules."""


def utc_now() -> datetime:
    return datetime.now(timezone.utc)


def utc_now_iso() -> str:
    return utc_now().strftime("%Y-%m-%dT%H:%M:%SZ")


def is_cache_fresh(entry: dict[str, Any], now: datetime | None = None) -> bool:
    checked_at = entry.get("checked_at")
    if not checked_at:
        return False
    status = str(entry.get("status") or "error")
    ttl_hours = CACHE_TTL_HOURS.get(status, 12)
    try:
        dt = datetime.strptime(checked_at, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
        ref_now = now or utc_now()
        return (ref_now - dt) < timedelta(hours=ttl_hours)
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


def validate_public_url(url: str, resolve_dns: bool = True) -> None:
    """Validate scheme, host, port, and resolved IP addresses against SSRF."""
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

    try:
        infos = socket.getaddrinfo(host, port or (443 if scheme == "https" else 80), type=socket.SOCK_STREAM)
    except socket.gaierror:
        # Let caller treat DNS lookup failures as dead domain
        raise

    if not infos:
        raise SSRFBlockedError(f"Не удалось разрешить IP для хоста: {host}")

    for _, _, _, _, sockaddr in infos:
        ip_str = sockaddr[0]
        if not is_public_ip(ip_str):
            raise SSRFBlockedError(f"Хост {host} указывает на внутренний IP {ip_str}")


class SafeRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Redirect handler with strict hop limit and SSRF check on every redirect."""

    max_redirections = MAX_REDIRECTS

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        hops = getattr(req, "_rf_redirect_count", 0) + 1
        if hops > MAX_REDIRECTS:
            raise SSRFBlockedError(f"Превышен лимит перенаправлений ({MAX_REDIRECTS})")

        abs_url = urllib.parse.urljoin(req.full_url, newurl)
        if should_skip_url(abs_url):
            raise SSRFBlockedError(f"Перенаправление на пропускаемый домен: {abs_url}")
        validate_public_url(abs_url, resolve_dns=True)

        new_req = super().redirect_request(req, fp, code, msg, headers, abs_url)
        if new_req is not None:
            setattr(new_req, "_rf_redirect_count", hops)
        return new_req



DAY_WORD_TO_OSM = {
    "mo": "Mo", "montag": "Mo", "montags": "Mo", "ma": "Mo", "maandag": "Mo", "mon": "Mo", "monday": "Mo", "lun": "Mo", "lundi": "Mo",
    "di": "Tu", "dienstag": "Tu", "dienstags": "Tu", "dinsdag": "Tu", "tu": "Tu", "tue": "Tu", "tuesday": "Tu", "mar": "Tu", "mardi": "Tu",
    "mi": "We", "mittwoch": "We", "mittwochs": "We", "wo": "We", "woensdag": "We", "we": "We", "wed": "We", "wednesday": "We", "mer": "We", "mercredi": "We",
    "do": "Th", "donnerstag": "Th", "donnerstags": "Th", "donderdag": "Th", "th": "Th", "thu": "Th", "thursday": "Th", "jeu": "Th", "jeudi": "Th",
    "fr": "Fr", "freitag": "Fr", "freitags": "Fr", "vr": "Fr", "vrijdag": "Fr", "fri": "Fr", "friday": "Fr", "ven": "Fr", "vendredi": "Fr",
    "sa": "Sa", "samstag": "Sa", "samstags": "Sa", "sonnabend": "Sa", "za": "Sa", "zaterdag": "Sa", "sat": "Sa", "saturday": "Sa", "sam": "Sa", "samedi": "Sa",
    "so": "Su", "sonntag": "Su", "sonntags": "Su", "zo": "Su", "zondag": "Su", "su": "Su", "sun": "Su", "sunday": "Su", "dim": "Su", "dimanche": "Su",
    "feiertag": "PH", "feiertage": "PH", "feiertags": "PH", "feestdag": "PH", "feestdagen": "PH", "ph": "PH", "holiday": "PH", "holidays": "PH",
}

_DAY_ALT = "|".join(sorted(DAY_WORD_TO_OSM.keys(), key=len, reverse=True))
SITE_HOURS_RULE_RE = re.compile(
    rf"(?<![a-zäöüß])"
    rf"(?P<days>(?:{_DAY_ALT})(?:\s*(?:[-–—]|bis|tot|to|/|&|,|\+|und|en|and)\s*(?:{_DAY_ALT})){{0,4}})"
    rf"\s*[:.]?\s*"
    rf"(?P<times>\d{{1,2}}[:.]\d{{2}}\s*(?:[-–—]|bis|tot|to)\s*\d{{1,2}}[:.]\d{{2}}"
    rf"(?:\s*(?:,|&|und|en|and)\s*\d{{1,2}}[:.]\d{{2}}\s*(?:[-–—]|bis|tot|to)\s*\d{{1,2}}[:.]\d{{2}})?)",
    re.I,
)


def _normalize_site_days(days_raw: str) -> str:
    tokens = re.split(r"(\s*(?:[-–—]|bis|tot|to|/|&|,|\+|und|en|and)\s*)", days_raw.strip(), flags=re.I)
    out: list[str] = []
    for tok in tokens:
        t_clean = tok.strip().lower()
        if not t_clean:
            continue
        if t_clean in DAY_WORD_TO_OSM:
            out.append(DAY_WORD_TO_OSM[t_clean])
        elif t_clean in ("-", "–", "—", "bis", "tot", "to"):
            out.append("-")
        else:
            out.append(",")
    joined = "".join(out)
    # Clean duplicate separators
    joined = re.sub(r",+", ",", joined).strip(",-")
    return joined


def _normalize_site_times(times_raw: str) -> str | None:
    pairs = re.findall(r"(\d{1,2})[:.](\d{2})\s*(?:[-–—]|bis|tot|to)\s*(\d{1,2})[:.](\d{2})", times_raw, flags=re.I)
    if not pairs:
        return None
    norm_ranges = []
    for h1, m1, h2, m2 in pairs:
        ih1, im1, ih2, im2 = int(h1), int(m1), int(h2), int(m2)
        if not (0 <= ih1 <= 24 and 0 <= im1 <= 59 and 0 <= ih2 <= 24 and 0 <= im2 <= 59):
            return None
        # Convert 00:00 end time to 24:00 (standard OSM format)
        if ih2 == 0 and im2 == 0 and ih1 > 0:
            ih2 = 24
        norm_ranges.append(f"{ih1:02d}:{im1:02d}-{ih2:02d}:{im2:02d}")
    return ", ".join(norm_ranges)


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
            oh = node.get("openingHours")
            if isinstance(oh, str) and len(oh.strip()) >= 6:
                return oh.strip()[:160]
            if isinstance(oh, list):
                strs = [str(x).strip() for x in oh if isinstance(x, str) and x.strip()]
                if strs:
                    return "; ".join(strs)[:220]
    return None


def extract_hours_from_text(text: str, raw_html: str = "") -> str | None:
    if raw_html:
        jld = extract_jsonld_hours(raw_html)
        if jld:
            return jld

    found: list[str] = []
    seen: set[str] = set()
    for m in SITE_HOURS_RULE_RE.finditer(text):
        days_norm = _normalize_site_days(m.group("days"))
        times_norm = _normalize_site_times(m.group("times"))
        if not days_norm or not times_norm:
            continue
        entry = f"{days_norm} {times_norm}"
        if entry not in seen:
            seen.add(entry)
            found.append(entry)
        if len(found) >= 6:
            break
    return "; ".join(found) if found else None


def html_to_clean_text(raw_html: str) -> str:
    cleaned = re.sub(r"<(script|style|noscript|svg)[^>]*>.*?</\1>", " ", raw_html, flags=re.I | re.S)
    cleaned = re.sub(r"<[^>]+>", " ", cleaned)
    cleaned = html_lib.unescape(cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    return cleaned


def extract_from_text(text: str, raw_html: str = "") -> dict[str, Any]:
    blob = " " + text.lower() + " "

    l1_found: list[str] = []
    l2_found: list[str] = []
    for keywords, l1, l2 in PRODUCT_RULES:
        matched = False
        for kw in keywords:
            if len(kw) <= 3:
                if re.search(rf"(?<![a-zäöüß]){re.escape(kw)}(?![a-zäöüß])", blob):
                    matched = True
                    break
            elif kw in blob:
                matched = True
                break
        if matched:
            if l1 not in l1_found:
                l1_found.append(l1)
            if l2 not in l2_found:
                l2_found.append(l2)

    payments_found: list[str] = []
    for pay_key, kws in PAYMENT_SITE_RULES.items():
        if any(kw in blob for kw in kws):
            payments_found.append(pay_key)

    organic = any(kw in blob for kw in ORGANIC_KEYWORDS)
    self_service = any(kw in blob for kw in SELF_SERVICE_KEYWORDS)
    is_24_7 = bool(re.search(r"24\s*/\s*7|rund um die uhr|24\s*stunden|24\s*uur", blob))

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


def fetch_and_analyze(url: str) -> dict[str, Any]:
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
        with opener.open(req, timeout=10) as resp:
            ctype = (resp.headers.get("Content-Type") or "").lower()
            if "text/html" not in ctype and "application/xhtml" not in ctype and ctype != "":
                return {
                    "status": "ok",
                    "http_code": resp.status,
                    "checked_at": utc_now_iso(),
                    "extracted": {},
                }
            raw_bytes = resp.read(MAX_HTML_BYTES)
            charset = resp.headers.get_content_charset() or "utf-8"
            try:
                raw_html = raw_bytes.decode(charset, errors="replace")
            except LookupError:
                raw_html = raw_bytes.decode("utf-8", errors="replace")

            text = html_to_clean_text(raw_html)
            extracted = extract_from_text(text, raw_html)
            return {
                "status": "ok",
                "http_code": resp.status,
                "checked_at": utc_now_iso(),
                "extracted": extracted,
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
    Merge website-extracted data into a point without equating website keywords
    to confirmed OSM product tags, and safely apply 24/7 signal.
    Returns (changed, newly_added_site_products_count).
    """
    changed = False
    newly_added = 0

    # 1. Products: keep confirmed OSM tags untouched, track website findings in `products_from_site`
    p_l1 = list(p.get("products_l1") or [])
    p_l2 = list(p.get("products_l2") or [])
    confirmed_set = set(p.get("products_confirmed") or [])
    from_site = list(p.get("products_from_site") or [])

    for k in ext.get("products_l1") or []:
        if k not in p_l1:
            p_l1.append(k)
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
    p["products_l2"] = p_l2
    if from_site:
        p["products_from_site"] = from_site

    # 2. Payments
    p_pays = list(p.get("payments") or [])
    for pk in ext.get("payments") or []:
        if pk not in p_pays:
            p_pays.append(pk)
            changed = True
    p["payments"] = p_pays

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

        # Do not override explicit restricted OSM hours on a vending-only point
        vending_has_restricted_hours = (
            is_vending_only and bool(raw_h) and not EXPLICIT_247_RE.search(raw_h)
        )
        self_has_restricted_hours = (
            bool(self_h) and not EXPLICIT_247_RE.search(self_h)
        )

        if not vending_has_restricted_hours and not self_has_restricted_hours:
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
    except Exception:
        return {}


def save_json(path: Path, data: Any, compact: bool = False) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if compact:
        text = json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n"
    else:
        text = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    path.write_text(text, encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description="RootFaro Website Bot-Enricher v1.3")
    parser.add_argument("--limit", type=int, default=120, help="Максимум новых сайтов за один запуск")
    parser.add_argument("--workers", type=int, default=8, help="Количество потоков")
    args = parser.parse_args()

    if not ALL_POINTS_FILE.exists():
        print("Файл data/all_points.json не найден — пропускаем обогащение.")
        return

    payload = json.loads(ALL_POINTS_FILE.read_text(encoding="utf-8"))
    points = payload.get("points", []) if isinstance(payload, dict) else payload
    cache = load_cache()

    url_priority: dict[str, int] = {}
    for p in points:
        url = (p.get("contacts") or {}).get("website")
        if not url or should_skip_url(url):
            continue
        if url in cache and is_cache_fresh(cache[url]):
            continue
        prio = 0
        if not p.get("products_l2"):
            prio += 10
        if not p.get("payments"):
            prio += 5
        if not (p.get("hours") or {}).get("raw"):
            prio += 6
        if url not in url_priority or prio > url_priority[url]:
            url_priority[url] = prio

    to_fetch = [
        u for u, _ in sorted(url_priority.items(), key=lambda kv: kv[1], reverse=True)[: args.limit]
    ]

    print(f"=== RootFaro Bot-Enricher v1.3: сайтов в очереди на проверку: {len(to_fetch)} (всего в кэше: {len(cache)}) ===", flush=True)

    checked_now = 0
    ok_now = 0
    dead_now = 0
    ssl_now = 0
    blocked_now = 0
    error_now = 0

    if to_fetch:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            future_map = {pool.submit(fetch_and_analyze, url): url for url in to_fetch}
            for fut in concurrent.futures.as_completed(future_map):
                url = future_map[fut]
                res = fut.result()
                cache[url] = res
                checked_now += 1
                st = res.get("status")
                if st == "ok":
                    ok_now += 1
                elif st == "dead":
                    dead_now += 1
                elif st == "ssl_error":
                    ssl_now += 1
                elif st == "blocked_ssrf":
                    blocked_now += 1
                else:
                    error_now += 1

        save_json(CACHE_FILE, cache)
        print(
            f"  Проверено сейчас: {checked_now} (живых: {ok_now}, не работают: {dead_now}, "
            f"битый SSL: {ssl_now}, заблокировано SSRF: {blocked_now}, временные ошибки: {error_now})",
            flush=True,
        )

    enriched_points_count = 0
    newly_added_products = 0
    dead_site_points: list[dict[str, str]] = []
    ssl_site_points: list[dict[str, str]] = []

    for p in points:
        contacts = p.get("contacts") or {}
        url = contacts.get("website")
        if not url or url not in cache:
            continue
        c = cache[url]
        st = c.get("status")

        if st == "dead":
            dead_site_points.append({"id": p["id"], "name": p["name"], "url": url})
            contacts["website"] = None
            p["contacts"] = contacts
            continue
        if st in ("ssl_error", "blocked_ssrf"):
            ssl_site_points.append({"id": p["id"], "name": p["name"], "url": url})
            contacts["website"] = None
            p["contacts"] = contacts
            continue
        if st != "ok":
            continue

        ext = c.get("extracted") or {}
        changed, added_cnt = apply_enrichment_to_point(p, ext)
        newly_added_products += added_cnt
        if changed:
            enriched_points_count += 1

    if isinstance(payload, dict):
        payload["points"] = points
        save_json(ALL_POINTS_FILE, payload, compact=True)
    else:
        save_json(ALL_POINTS_FILE, points, compact=True)

    report_data = {
        "updated_at": utc_now_iso(),
        "checked_this_run": checked_now,
        "ok_this_run": ok_now,
        "dead_this_run": dead_now,
        "ssl_error_this_run": ssl_now,
        "blocked_ssrf_this_run": blocked_now,
        "error_this_run": error_now,
        "total_cached_sites": len(cache),
        "enriched_points": enriched_points_count,
        "added_product_tags": newly_added_products,
        "dead_sites_total": len(dead_site_points),
        "ssl_sites_total": len(ssl_site_points),
        "dead_sites_sample": dead_site_points[:20],
        "ssl_sites_sample": ssl_site_points[:20],
    }
    save_json(ENRICH_REPORT_FILE, report_data)

    if REPORT_FILE.exists():
        rep = REPORT_FILE.read_text(encoding="utf-8")
        marker = "\n## Бот-обогатитель сайтов"
        if marker in rep:
            rep = rep.split(marker)[0]
        extra = [
            "",
            "## Бот-обогатитель сайтов",
            f"- **Проверено сайтов за запуск:** {checked_now} (живых: {ok_now}, мёртвых: {dead_now}, битый SSL: {ssl_now}, SSRF-блок: {blocked_now}, временные ошибки: {error_now})",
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
