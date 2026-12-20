#!/bin/sh
# K-green-head: `workspace new WS --base green` checks out the revision the server
# publishes as green, and refuses rather than guessing when it cannot read it.
#
# Green is a SERVED READ: `mochi-statement-check` writes URL/statements/green.json
# ({at, heads, context, checked}) when green advances, and the client resolves the
# token to `at` before `parseA`, so what follows is an ordinary `--base N` checkout
# and the base marker, the store and every proof about them are untouched. Main
# stays the record; green is the lagging pointer (the Kensa coordinator's option
# (a), approved by Kiran).
#
# The fixture puts a tiny front proxy in front of a real mochid: the proxy answers
# /statements/green.json itself -- on the box that file is served by Caddy, not by
# mochid -- and forwards everything else, so this is a real checkout against a real
# daemon rather than a mocked one.
#
# Four cases, because the refusals matter as much as the success: checking out the
# wrong revision is worse than not checking one out.
#   green published      -> the workspace's base marker is that revision
#   green absent (404)   -> refused, no workspace made
#   green malformed      -> refused, no workspace made
#   no --remote          -> refused, and says green is the server's to publish
# Usage: tools/fuzz/regress/base_green.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
R=$(cd "$(dirname "$0")/../../.." && pwd)
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] || { echo "setup: no mochi at $M"; exit 2; }
[ -x "$D" ] || { echo "setup: no mochid at $D"; exit 2; }
command -v python3 >/dev/null 2>&1 || { echo "setup: python3 is not on PATH"; exit 2; }
T=$(mktemp -d); DPID=; PPID_=
trap 'for p in $DPID $PPID_; do kill "$p" 2>/dev/null; done; rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; MOCHI_TOKEN=tok; export MOCHI_DISK_FLOOR MOCHI_TOKEN
echo tok > "$T/token"

mkdir -p "$T/S" "$T/src" "$T/C" || exit 2
printf 'one\n' > "$T/src/a.txt"
cd "$T/S" || exit 2
$M init >/dev/null 2>&1 || { echo "setup: init failed"; exit 2; }
$M snapshot --agent a --intent "the store" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot failed"; exit 2; }
printf 'two\n' > "$T/src/a.txt"
$M snapshot --agent a --intent "second" "$T/src" >/dev/null 2>&1 || { echo "setup: second snapshot failed"; exit 2; }
GREEN=1   # deliberately NOT head, so a wrong resolution is visible
HEAD=$($M log -n 1 2>/dev/null | awk '{print $1}')
[ "$HEAD" != "$GREEN" ] || { echo "setup: green and head coincide, so this proves nothing"; exit 2; }

DPORT=$(python3 "$R/tools/remote/free_port.py") || { echo "setup: no free port"; exit 2; }
PPORT=$(python3 "$R/tools/remote/free_port.py") || { echo "setup: no free port"; exit 2; }
("$D" serve --port "$DPORT" --token-file "$T/token") > "$T/daemon.log" 2>&1 & DPID=$!
i=0; while [ $i -lt 1200 ]; do grep -q "ready on" "$T/daemon.log" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
grep -q "ready on" "$T/daemon.log" 2>/dev/null || { echo "setup: daemon did not come up"; exit 2; }

# the front proxy: answers /statements/green.json, forwards the rest to mochid
cat > "$T/front.py" <<'PY'
import http.server, os, socket, sys, urllib.request
GREEN, DPORT, PPORT = sys.argv[1], sys.argv[2], int(sys.argv[3])
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def _green(self):
        if GREEN == 'absent':
            self.send_error(404); return True
        body = (b'{"at":' + GREEN.encode() + b',"heads":[' + GREEN.encode() + b'],"schema":2}'
                if GREEN != 'malformed' else b'not json at all')
        self.send_response(200); self.send_header('Content-Length', str(len(body)))
        self.send_header('Content-Type', 'application/json'); self.end_headers()
        self.wfile.write(body); return True
    def _pass(self, body=None):
        url = 'http://127.0.0.1:%s%s' % (DPORT, self.path)
        req = urllib.request.Request(url, data=body, method=self.command)
        for k, v in self.headers.items():
            if k.lower() not in ('host', 'content-length'): req.add_header(k, v)
        try:
            with urllib.request.urlopen(req, timeout=600) as r:
                data = r.read(); self.send_response(r.status)
                self.send_header('Content-Length', str(len(data))); self.end_headers()
                self.wfile.write(data)
        except urllib.error.HTTPError as e:
            data = e.read(); self.send_response(e.code)
            self.send_header('Content-Length', str(len(data))); self.end_headers()
            self.wfile.write(data)
        except Exception:
            try: self.send_error(502)
            except Exception: pass
    def do_GET(self):
        if self.path.endswith('/statements/green.json'): self._green(); return
        self._pass()
    def do_POST(self):
        n = int(self.headers.get('Content-Length') or 0)
        self._pass(self.rfile.read(n) if n else b'')
http.server.ThreadingHTTPServer(('127.0.0.1', PPORT), H).serve_forever()
PY

start_front() { # start_front GREENVALUE
  [ -z "${PPID_:-}" ] || { kill "$PPID_" 2>/dev/null; wait "$PPID_" 2>/dev/null; }
  python3 "$T/front.py" "$1" "$DPORT" "$PPORT" > "$T/front.log" 2>&1 & PPID_=$!
  i=0; while [ $i -lt 200 ]; do
    python3 - "$PPORT" <<'PY' 2>/dev/null && break
import socket, sys
s = socket.socket(); s.settimeout(0.3)
sys.exit(0 if s.connect_ex(('127.0.0.1', int(sys.argv[1]))) == 0 else 1)
PY
    i=$((i+1)); sleep 0.05; done
}
URL=http://127.0.0.1:$PPORT
bad=0
cd "$T/C" || exit 2

start_front "$GREEN"
out=$($M workspace new w1 --base green --remote "$URL" 2>&1); rc=$?
marker=$(cat "$T/C/ws/w1/.mochi/base" 2>/dev/null | tr -d '\n ')
if [ "$rc" != 0 ] || [ "$marker" != "$GREEN" ]; then
  echo "FAIL: --base green did not check out the published revision (exit $rc, marker '$marker', green $GREEN)"
  printf '%s\n' "$out" | head -3; bad=1
else
  echo "green published $GREEN (head $HEAD): base marker is $marker"
fi

start_front absent
out=$($M workspace new w2 --base green --remote "$URL" 2>&1); rc=$?
[ "$rc" != 0 ] && [ ! -d "$T/C/ws/w2" ] || {
  echo "FAIL: an absent green was not refused (exit $rc)"; printf '%s\n' "$out" | head -3; bad=1; }

start_front malformed
out=$($M workspace new w3 --base green --remote "$URL" 2>&1); rc=$?
case "$out" in *"not JSON"*) ;; *) echo "FAIL: a malformed green was not named as such: $out"; bad=1 ;; esac
[ "$rc" != 0 ] && [ ! -d "$T/C/ws/w3" ] || { echo "FAIL: a malformed green was not refused"; bad=1; }

out=$($M workspace new w4 --base green 2>&1); rc=$?
case "$out" in *"needs --remote"*) ;; *) echo "FAIL: --base green without --remote was not refused clearly: $out"; bad=1 ;; esac
[ "$rc" != 0 ] || { echo "FAIL: --base green without --remote exited 0"; bad=1; }

[ "$bad" = 0 ] && echo "ok: green resolves to the published revision; absent, malformed and remote-less all refuse"
exit $bad
