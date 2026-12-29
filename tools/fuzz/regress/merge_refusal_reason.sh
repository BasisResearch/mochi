#!/bin/sh
# Before publishing a merge the client asks /api/checked-merge. Any failure used to read "this
# server cannot enforce the joined-tree statement gate; upgrade it": a job pointed at a project
# that does not exist was told so 7,600 times. Each failure must name itself.
set -eu
M=${1:?usage: merge_refusal_reason.sh MOCHI [MOCHID]}
case $M in /*) ;; *) M=$PWD/$M ;; esac
T=$(mktemp -d); S=
trap '[ -z "$S" ] || kill "$S" 2>/dev/null; rm -rf "$T"' EXIT; cd "$T"
MOCHI_TELEMETRY=0; export MOCHI_TELEMETRY
cat > s.py <<'PY'
import http.server
R = {"missing": (404, b""), "old": (404, b"not found\n"), "older": (200, b"mochi checked merge 1\n"),
     "proxy": (502, b"<html>Bad Gateway</html>"),
     "private": (401, b"this project is private: set MOCHI_TOKEN or ~/.config/mochi/tokens/NAME\n")}
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        code, body = R[self.path.split("/")[1]]
        self.send_response(code); self.send_header("Content-Length", str(len(body))); self.end_headers()
        self.wfile.write(body)
    def do_POST(self):
        open("posted", "a").write(self.path + "\n"); self.send_error(500)
    def log_message(self, *a): pass
s = http.server.HTTPServer(("127.0.0.1", 0), H)
open("port.new", "w").write(str(s.server_port)); __import__("os").rename("port.new", "port")
s.serve_forever()
PY
python3 -I s.py & S=$!
n=0; while [ ! -f port ]; do n=$((n + 1)); [ $n -lt 100 ] || { echo "FAIL: no test server"; exit 1; }; sleep 0.1; done
U=http://127.0.0.1:$(cat port)
rc=0
check() { # check URL WANT: both commands that publish a merge refuse with WANT, and send nothing
  for c in "workspace new w --base head" "refresh w"; do
    code=0
    # shellcheck disable=SC2086
    "$M" $c --remote "$1" > out 2>&1 < /dev/null || code=$?
    if [ $code = 0 ] || ! grep -qF "$2" out || ! grep -q 'nothing sent' out; then
      echo "REPRODUCED: mochi $c at $1 exits $code without saying \"$2\":"; sed 's/^/    /' out; rc=1
    fi
    if [ "$2" != "too old" ] && grep -q 'upgrade it' out; then
      echo "REPRODUCED: $1 is told to upgrade its server"; rc=1
    fi
  done
}
check "$U/missing" "there is no Mochi project at $U/missing"
check "$U/old" "too old"
check "$U/older" "too old"
check "$U/proxy" "answered HTTP 502"
check "$U/private" "this project is private"
kill "$S"; wait "$S" 2>/dev/null || :; S=
check "$U/missing" "could not reach $U/missing"
[ ! -e posted ] || { echo "REPRODUCED: a refused merge was sent: $(cat posted)"; rc=1; }
[ $rc = 0 ] && echo "merge_refusal_reason: every failure names itself, pass"
exit $rc
