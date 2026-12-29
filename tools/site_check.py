#!/usr/bin/env python3
"""Open every view of a built forge site in a real browser and report what
broke: a request answered 4xx or 5xx, an error the page raised, or a view
that never finished loading. Writes a screenshot of each view.

The site is served over http, since browsers refuse the `file://` fetches the
page needs for provenance, colours, outlines and raw files. Firefox runs
headless under Marionette, so each view is driven in one browser: navigate,
wait until the page stops changing, read the errors it collected, photograph
it. The server's log supplies the response codes.

Usage:
    tools/site_check.py SITE_DIR [--shots DIR] [--browser PATH] [--port N]
                                 [--project NAME] [--route '#/...'] [--keep]

Without `--route` it checks the project list (and, when the index has a front README, that
it shows with every image loaded: C30), then, for the first project (or
`--project`), the home, a directory, a file, a Markdown file rendered, as code and at a
line permalink, a Lean file with its provenance and outline, the changes, one change, the history, conflicts, agents, proofs,
a search, and the 404 page.
"""
import base64
import json
import os
import re
import socket
import subprocess
import sys
import threading
import time
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer

BROWSERS = [os.path.expanduser("~/.local/share/vibefox/result/bin/firefox"),
            "firefox", "chromium", "google-chrome"]
JS_ERROR = re.compile(r"JavaScript error: .*")
IGNORE = ("resource://", "chrome://", "XPIDatabase", "SharedDataMap", "nimbus",
          "services-settings", "NetworkError when attempting to fetch resource",
          "Marionette", "about:blank")

# Collected in the page: anything it throws or logs as an error, and any
# request the browser could not make.
COLLECTOR = """
window.__forgeErrors = window.__forgeErrors || [];
if (!window.__forgeHooked) {
  window.__forgeHooked = true;
  window.addEventListener("error", e => window.__forgeErrors.push("error: " + e.message));
  window.addEventListener("unhandledrejection",
    e => window.__forgeErrors.push("rejected: " + (e.reason && e.reason.message || e.reason)));
  const ce = console.error;
  console.error = function () {
    window.__forgeErrors.push("console.error: " + Array.from(arguments).join(" "));
    return ce.apply(console, arguments);
  };
}
return window.__forgeErrors;
"""


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True


def serve(root, port):
    class Handler(SimpleHTTPRequestHandler):
        def __init__(self, *a, **kw):
            super().__init__(*a, directory=root, **kw)

        def log_message(self, fmt, *args):
            Handler.log.append(fmt % args)
    Handler.log = []
    httpd = Server(("127.0.0.1", port), Handler)
    threading.Thread(target=httpd.serve_forever, daemon=True).start()
    return httpd, Handler.log


def browser(path=None):
    for b in ([path] if path else []) + BROWSERS:
        if b and (os.path.exists(b) or
                  subprocess.run(["which", b], capture_output=True).returncode == 0):
            return b
    sys.exit("no browser found: pass --browser")


class Firefox:
    """Just enough Marionette to drive one headless browser."""

    def __init__(self, binary, profile, port=2828, size=(1280, 1000)):
        os.makedirs(profile, exist_ok=True)
        self.errlog = os.path.join(profile, "stderr.log")
        self.err = open(self.errlog, "w+")
        self.proc = subprocess.Popen(
            [binary, "--headless", "--marionette", "--profile", profile,
             f"--window-size={size[0]},{size[1]}", "about:blank"],
            stdout=subprocess.DEVNULL, stderr=self.err)
        sock = None
        for _ in range(80):
            try:
                sock = socket.create_connection(("127.0.0.1", port), 1)
                break
            except OSError:
                time.sleep(0.5)
        if not sock:
            sys.exit("Firefox did not start Marionette")
        sock.settimeout(120)
        self.f = sock.makefile("rwb")
        self.n = 0
        self._recv()                                    # the hello packet
        self.call("WebDriver:NewSession", {"capabilities": {}})

    def _recv(self):
        size = b""
        while True:
            c = self.f.read(1)
            if not c:
                raise RuntimeError("Marionette closed")
            if c == b":":
                break
            size += c
        return json.loads(self.f.read(int(size)))

    def call(self, name, params=None):
        self.n += 1
        msg = json.dumps([0, self.n, name, params or {}]).encode()
        self.f.write(str(len(msg)).encode() + b":" + msg)
        self.f.flush()
        reply = self._recv()
        if reply[2]:
            raise RuntimeError(f"{name}: {reply[2]}")
        return reply[3]

    def script(self, src):
        return self.call("WebDriver:ExecuteScript", {"script": src, "args": []})["value"]

    def go(self, url):
        self.call("WebDriver:Navigate", {"url": url})

    def settle(self, tries=40, pause=0.25):
        """Wait until the page stops changing and nothing says Loading."""
        last = None
        for _ in range(tries):
            text = self.script("return document.body.innerText")
            if text == last and "Loading…" not in text:
                return True
            last = text
            time.sleep(pause)
        return "Loading…" not in (last or "")

    def shot(self, path):
        try:
            data = self.call("WebDriver:TakeScreenshot", {"full": True})["value"]
        except RuntimeError:  # a page taller than Firefox's 65,535-pixel limit: the viewport
            data = self.call("WebDriver:TakeScreenshot", {"full": False})["value"]
        with open(path, "wb") as fh:
            fh.write(base64.b64decode(data))

    def stderr_since(self, mark):
        self.err.flush()
        with open(self.errlog) as fh:
            return fh.read()[mark:]

    def mark(self):
        self.err.flush()
        return os.path.getsize(self.errlog)

    def close(self):
        try:
            self.call("Marionette:Quit", {})
        except Exception:
            self.proc.terminate()
        self.err.close()


def routes_for(site_dir, project, extra):
    if extra:
        return [(f"route{i}", r) for i, r in enumerate(extra)]
    page = os.path.join(site_dir, project, "index.html")
    data = open(page, encoding="utf-8").read()
    marker = '<script id="forge-data" type="application/json">'
    i = data.index(marker) + len(marker)
    d = json.loads(data[i:data.index("</script>", i)].replace("<\\/", "</"))
    f, here = d["forge"], os.path.join(site_dir, project)
    paths = json.load(open(os.path.join(here, "part/paths.json"), encoding="utf-8"))["paths"]
    lean = next((p for p in paths if os.path.exists(os.path.join(here, "outline", p + ".json"))), None)
    md = next((p for p in paths if re.search(r"\.(md|markdown)$", p, re.I) and "/" in p), None)
    other = next((p for p in paths if p != lean and p != md), None)
    dirs = sorted({os.path.dirname(p) for p in paths} - {""}, key=lambda p: (-p.count("/"), p))
    changes = [c["id"] for c in f["recent"]["changes"]]
    blocks = os.path.join(here, "part/changes")
    first = min(int(b[:-5]) for b in os.listdir(blocks)) if changes else 0
    if changes:                                     # the oldest one: not in the page itself
        with open(os.path.join(blocks, f"{first}.json"), encoding="utf-8") as fh:
            changes.insert(0, json.load(fh)["changes"][0]["id"])
    out = [("home", "#/")]
    if dirs:
        out.append(("tree", "#/tree/" + dirs[0]))
    if other:
        out.append(("file", "#/blob/" + other))
    if md:
        out += [("markdown", "#/blob/" + md),
                ("markdown-code", "#/blob/" + md + "?src=1"),
                ("markdown-lines", "#/blob/" + md + "?lines=3-5")]
    if lean:
        out.append(("file-outline", "#/blob/" + lean + "?outline=1&blame=1&lines=3-6"))
    out.append(("changes", "#/changes"))
    if changes:
        out += [("change", "#/change/" + str(changes[-1])), ("change-oldest", "#/change/" + str(changes[0]))]
    out += [("history", "#/history/"), ("conflicts", "#/conflicts"), ("agents", "#/agents"),
            ("proofs", "#/proofs"), ("search", "#/search?q=the")]
    return out


def index_data(site_dir):
    data = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    marker = '<script id="forge-data" type="application/json">'
    i = data.index(marker) + len(marker)
    return json.loads(data[i:data.index("</script>", i)].replace("<\\/", "</"))


def front_problems(ff, site_dir):
    """The index shows the front project's README above the list (C30): the card is there,
    and every image it has loaded (from the project's raw/), so a logo is not a broken image."""
    fr = index_data(site_dir).get("front")
    if not fr:
        return []
    got = ff.script("""
      const c = document.querySelector('.card.readme.front');
      if (!c) return null;
      return {text: c.innerText.length,
              imgs: Array.from(c.querySelectorAll('img')).map(i => [i.getAttribute('src'), i.complete && i.naturalWidth > 0])};
    """)
    if not got:
        return ["front page: no README card for " + fr["project"]]
    out = [] if got["text"] > 0 else ["front page: the README card is empty"]
    wanted = len(re.findall(r"!\[[^\]]*\]\(|<img ", "\n".join(fr["lines"])))
    if wanted and not got["imgs"]:
        out.append(f"front page: the README has {wanted} images, the card shows none")
    out += [f"front page: image did not load: {src}" for src, ok in got["imgs"] if not ok]
    print(f"        front: {fr['project']}/{fr['path']}, {len(got['imgs'])} images, "
          f"{sum(1 for _, ok in got['imgs'] if ok)} loaded")
    return out


def main(argv):
    site_dir, shots, bpath, port, project, extra, keep = None, None, None, 8771, None, [], False
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--shots":
            shots = argv[i + 1]; i += 2
        elif a == "--browser":
            bpath = argv[i + 1]; i += 2
        elif a == "--port":
            port = int(argv[i + 1]); i += 2
        elif a == "--project":
            project = argv[i + 1]; i += 2
        elif a == "--route":
            extra.append(argv[i + 1]); i += 2
        elif a == "--keep":
            keep = True; i += 1
        elif a.startswith("-"):
            sys.exit(__doc__)
        elif site_dir is None:
            site_dir = a; i += 1
        else:
            sys.exit(__doc__)
    if not site_dir:
        sys.exit(__doc__)
    shots = shots or os.path.join(site_dir, ".shots")
    os.makedirs(shots, exist_ok=True)
    if project is None:
        project = next(d for d in sorted(os.listdir(site_dir))
                       if os.path.isdir(os.path.join(site_dir, d)) and not d.startswith("."))

    httpd, log = serve(os.path.abspath(site_dir), port)
    base = f"http://127.0.0.1:{port}"
    ff = Firefox(browser(bpath), os.path.join(shots, ".profile"))
    views = [("index", base + "/index.html"), ("index-search", base + "/index.html#/search?q=the")] + \
            [(n, f"{base}/{project}/index.html{r}") for n, r in routes_for(site_dir, project, extra)] + \
            [("404", base + "/404.html")]
    bad = []
    try:
        for name, url in views:
            before, mark = len(log), ff.mark()
            ff.go(url)
            settled = ff.settle()
            errors = ff.script(COLLECTOR) or []
            ff.shot(os.path.join(shots, name + ".png"))
            responses = log[before:]
            bad_http = [r for r in responses if re.search(r'" [45]\d\d ', r)]
            stderr = [m.group(0) for m in JS_ERROR.finditer(ff.stderr_since(mark))
                      if not any(s in m.group(0) for s in IGNORE)]
            problems = errors + stderr + ([] if settled else ["never finished loading"])
            if name == "index":
                problems += front_problems(ff, site_dir)
            status = "ok" if not problems and not bad_http else "FAILED"
            if status == "FAILED":
                bad.append(name)
            print(f"{status:7} {name:14} {len(responses):3} requests  {url}")
            for e in problems:
                print("        page: " + str(e)[:300])
            for r in bad_http:
                print("        http: " + r)
    finally:
        ff.close()
        httpd.shutdown()
    print(f"\n{len(views) - len(bad)}/{len(views)} views clean, screenshots in {shots}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
