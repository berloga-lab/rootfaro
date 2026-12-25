#!/usr/bin/env python3
"""
RootFaro Bot-Enricher (v1.1)
- Visits farm/producer websites from data/all_points.json with strict SSL validation
- Caches results in data/enriched_cache.json (refreshes every 30 days)
- Extracts missing products (L1/L2), payments, organic/bio, self-service / 24/7 cues
- Detects dead websites (404/410/DNS) and broken SSL certificates so users never hit red browser warning screens
- Merges enriched attributes back into compact data/all_points.json and appends summary to REPORT.md
"""

from __future__ import annotations

import argparse
import concurrent.futures
import html as html_lib
import json
import re
import socket
import ssl
import urllib.error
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

USER_AGENT = "RootFaro-Bot/1.1 (+https://github.com/berloga-lab/rootfaro)"
CACHE_TTL_DAYS = 30
MAX_HTML_BYTES = 350_000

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


def utc_now() -> datetime:
    return datetime.now(timezone.utc)


def utc_now_iso() -> str:
    return utc_now().strftime("%Y-%m-%dT%H:%M:%SZ")


def is_cache_fresh(entry: dict[str, Any]) -> bool:
    checked_at = entry.get("checked_at")
    if not checked_at:
        return False
    try:
        dt = datetime.strptime(checked_at, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
        return (utc_now() - dt) < timedelta(days=CACHE_TTL_DAYS)
    except Exception:
        return False


def should_skip_url(url: str) -> bool:
    u = url.lower()
    return any(dom in u for dom in SKIP_DOMAINS)


def html_to_clean_text(raw_html: str) -> str:
    cleaned = re.sub(r"<(script|style|noscript|svg)[^>]*>.*?</\1>", " ", raw_html, flags=re.I | re.S)
    cleaned = re.sub(r"<[^>]+>", " ", cleaned)
    cleaned = html_lib.unescape(cleaned)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    return cleaned


def extract_from_text(text: str) -> dict[str, Any]:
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

    return {
        "products_l1": l1_found,
        "products_l2": l2_found,
        "payments": payments_found,
        "organic": organic,
        "self_service": self_service,
        "is_24_7": is_24_7,
    }


def fetch_and_analyze(url: str) -> dict[str, Any]:
    ctx = ssl.create_default_context()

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
        with urllib.request.urlopen(req, timeout=10, context=ctx) as resp:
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
            extracted = extract_from_text(text)
            return {
                "status": "ok",
                "http_code": resp.status,
                "checked_at": utc_now_iso(),
                "extracted": extracted,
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
    parser = argparse.ArgumentParser(description="RootFaro Website Bot-Enricher v1.1")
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
        if url not in url_priority or prio > url_priority[url]:
            url_priority[url] = prio

    to_fetch = [
        u for u, _ in sorted(url_priority.items(), key=lambda kv: kv[1], reverse=True)[: args.limit]
    ]

    print(f"=== RootFaro Bot-Enricher: сайтов в очереди на проверку: {len(to_fetch)} (всего в кэше: {len(cache)}) ===", flush=True)

    checked_now = 0
    ok_now = 0
    dead_now = 0
    ssl_now = 0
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
                else:
                    error_now += 1

        save_json(CACHE_FILE, cache)
        print(
            f"  Проверено сейчас: {checked_now} (живых: {ok_now}, не работают: {dead_now}, "
            f"битый SSL: {ssl_now}, ошибки/таймауты: {error_now})",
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
        if st == "ssl_error":
            ssl_site_points.append({"id": p["id"], "name": p["name"], "url": url})
            contacts["website"] = None
            p["contacts"] = contacts
            continue
        if st != "ok":
            continue

        ext = c.get("extracted") or {}
        changed = False

        p_l1 = list(p.get("products_l1") or [])
        p_l2 = list(p.get("products_l2") or [])
        before_l2 = len(p_l2)

        for k in ext.get("products_l1") or []:
            if k not in p_l1:
                p_l1.append(k)
                changed = True
        for k in ext.get("products_l2") or []:
            if k not in p_l2:
                p_l2.append(k)
                changed = True

        if len(p_l2) > before_l2:
            newly_added_products += (len(p_l2) - before_l2)

        p["products_l1"] = p_l1
        p["products_l2"] = p_l2

        p_pays = list(p.get("payments") or [])
        for pk in ext.get("payments") or []:
            if pk not in p_pays:
                p_pays.append(pk)
                changed = True
        p["payments"] = p_pays

        if ext.get("organic") and not p.get("organic"):
            p["organic"] = True
            changed = True
        if ext.get("self_service") and not p.get("self_service"):
            p["self_service"] = True
            changed = True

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
            f"- **Проверено сайтов за запуск:** {checked_now} (живых: {ok_now}, мёртвых: {dead_now}, битый SSL: {ssl_now}, таймаут/ошибка: {error_now})",
            f"- **Всего в кэше бота:** {len(cache)} сайтов",
            f"- **Дополнено карточек данными с сайтов:** **{enriched_points_count}** (+{newly_added_products} тегов продуктов)",
            f"- **Скрыто проблемных ссылок (мёртвых / битый SSL):** {len(dead_site_points)} / {len(ssl_site_points)}",
        ]
        REPORT_FILE.write_text(rep.rstrip() + "\n" + "\n".join(extra) + "\n", encoding="utf-8")

    print(
        f"Готово! Обогащено карточек: {enriched_points_count} (+{newly_added_products} тегов продуктов). "
        f"Скрыто битых ссылок: мёртвых={len(dead_site_points)}, SSL={len(ssl_site_points)}.",
        flush=True,
    )


if __name__ == "__main__":
    main()
