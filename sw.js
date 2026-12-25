/* RootFaro Service Worker (v1.0) — Offline-capable PWA */
const CACHE_NAME = "rootfaro-shell-v1";
const DATA_CACHE = "rootfaro-data-v1";

const PRECACHE_URLS = [
  "./",
  "./index.html",
  "./manifest.json",
  "./icon-192.png",
  "./icon-512.png",
  "./i18n/en.json"
];

self.addEventListener("install", function (event) {
  event.waitUntil(
    caches.open(CACHE_NAME).then(function (cache) {
      return Promise.all(
        PRECACHE_URLS.map(function (url) {
          return cache.add(url).catch(function () {});
        })
      );
    }).then(function () {
      return self.skipWaiting();
    })
  );
});

self.addEventListener("activate", function (event) {
  event.waitUntil(
    caches.keys().then(function (keys) {
      return Promise.all(
        keys.map(function (k) {
          if (k !== CACHE_NAME && k !== DATA_CACHE) {
            return caches.delete(k);
          }
        })
      );
    }).then(function () {
      return self.clients.claim();
    })
  );
});

function isDataOrI18nRequest(url) {
  return (
    url.pathname.indexOf("/data/") !== -1 ||
    url.pathname.indexOf("/i18n/") !== -1 ||
    url.pathname.endsWith(".json")
  );
}

self.addEventListener("fetch", function (event) {
  const req = event.request;
  if (req.method !== "GET") return;

  const url = new URL(req.url);

  // Never intercept external geocoder or live tile requests
  if (url.origin !== self.location.origin) {
    return;
  }

  // Network-first for HTML, JSON data, and i18n packs (fresh online, works offline!)
  if (req.mode === "navigate" || isDataOrI18nRequest(url)) {
    const targetCache = isDataOrI18nRequest(url) ? DATA_CACHE : CACHE_NAME;
    // Strip ?v=... cache-buster when storing/matching offline cache key
    const cleanKey = new Request(url.origin + url.pathname);

    event.respondWith(
      fetch(req)
        .then(function (resp) {
          if (resp && resp.ok) {
            const copy = resp.clone();
            caches.open(targetCache).then(function (c) {
              c.put(cleanKey, copy);
            });
          }
          return resp;
        })
        .catch(function () {
          return caches.match(cleanKey).then(function (cached) {
            return cached || caches.match("./index.html");
          });
        })
    );
    return;
  }

  // Cache-first for static assets (icons, etc.)
  event.respondWith(
    caches.match(req).then(function (cached) {
      if (cached) return cached;
      return fetch(req).then(function (resp) {
        if (resp && resp.ok) {
          const copy = resp.clone();
          caches.open(CACHE_NAME).then(function (c) {
            c.put(req, copy);
          });
        }
        return resp;
      });
    })
  );
});
