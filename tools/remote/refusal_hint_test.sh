#!/bin/sh
# C31-R-refusal-hint: a refusal that ARRIVED must not be reported as a lost reply.
#
# Every 503 mochid emits is a refusal issued before the request was applied
# (store-not-loaded, the admission refusals land-queue-full/read-slots-full,
# too-many-connections, and readFailureBytes' read-cap paths), so for those the agent is
# told plainly that nothing was applied. Telling it to go and check `mochi log` instead
# wastes its time and invites the resend that landed change 848 twice -- the lead's rule.
#
# A 503 from a PROXY is the opposite case: nginx answers 503 for an upstream that
# accepted the request and may still be applying it. That one must keep the cautious
# wording, so an HTML body is deliberately NOT treated as one of our own refusals.
set -eu
B=$(cd "$(dirname "$0")/../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
# the cases run from a temporary directory, so a relative binary would vanish: resolve it
# here rather than failing later on a missing body with a confusing message
case "$M" in /*) ;; *) M=$(cd "$(dirname "$M")" && pwd)/$(basename "$M") ;; esac
T=$(mktemp -d); PID=
cleanup() { if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || :; wait "$PID" 2>/dev/null || :; fi; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $*"; exit 1; }
ok() { printf '  ok   %s\n' "$1"; }
export MOCHI_CACHE="$T/cache"
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_TOKEN

PORT=$(python3 "$(dirname "$0")/free_port.py")
URL=http://127.0.0.1:$PORT

# One stub, three behaviours, chosen by a file so the port stays put between cases.
cat > "$T/stub.py" <<'PY'
import sys, pathlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
mode_file = pathlib.Path(sys.argv[2])
CASES = {
    # our own refusal: 503 with a short text/plain reason
    "refusal": (503, "text/plain", b"the read exceeded its time cap\n"),
    # a real no-answer: the proxy could not reach the daemon at all
    "noanswer": (502, "text/plain", b""),
    # a proxy 503 for an upstream that may still be working: HTML, and NOT ours
    "proxy": (503, "text/html", b"<html><head><title>503 Service Unavailable</title></head></html>"),
}
class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_GET(self):
        code, ctype, body = CASES[mode_file.read_text().strip()]
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)
    do_POST = do_GET
ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
PY
printf 'refusal\n' > "$T/mode"
python3 "$T/stub.py" "$PORT" "$T/mode" & PID=$!
i=0
until curl -s -o /dev/null "$URL/api/project" 2>/dev/null; do
  i=$((i+1)); [ "$i" -lt 200 ] || fail "stub did not start"; sleep 0.05
done

# `workspace status` is the command whose refusal matters and the one that reaches the
# hint. (`log --remote` goes through forgeGetB, which prints no hint at all -- a separate
# gap, noted and not fixed here.)
mkdir -p "$T/w/ws/a/.mochi"
printf '1\n' > "$T/w/ws/a/.mochi/base"
run() {
  printf '%s\n' "$1" > "$T/mode"
  (cd "$T/w" && "$M" workspace status a --remote "$URL") > "$T/out" 2>&1 || :
}
has() { grep -qF -- "$2" "$T/out" || fail "$1: expected to say: $2"; }
hasnt() { grep -qF -- "$2" "$T/out" && fail "$1: must NOT say: $2"; return 0; }

# 1. A refusal that arrived: the server's reason, said plainly, with no retry advice.
run refusal
has  refusal "the read exceeded its time cap"
has  refusal "refused this request and did not apply it"
hasnt refusal "may have been applied"
hasnt refusal "FIRST find out whether it landed"
ok "503 with a reason: refused, not applied, reason shown"

# 2. A real no-answer keeps the cautious wording unchanged.
run noanswer
has  noanswer "may have been applied"
has  noanswer "FIRST find out whether it landed"
hasnt noanswer "did not apply it"
ok "502 with no body: still 'may have been applied'"

# 3. A proxy's HTML 503 is NOT one of ours, so it stays cautious.
run proxy
has  proxy "may have been applied"
hasnt proxy "did not apply it"
ok "503 with an HTML body from a proxy: still cautious"

echo "refusal_hint_test: ok"
