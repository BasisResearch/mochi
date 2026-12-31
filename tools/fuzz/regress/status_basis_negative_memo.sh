#!/bin/sh
# A future base cannot be cached as permanently unavailable. Check it across a landing and restart.
. "$(dirname "$0")/../checked_store.sh"
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
R=$(cd "$(dirname "$0")/../../.." && pwd)
M=${1:-$B/mochi}; D=${2:-$B/mochid}
fail() { echo "setup: $1"; exit 2; }
[ -x "$M" ] || fail "no mochi at $M"
[ -x "$D" ] || fail "no mochid at $D"
command -v python3 >/dev/null 2>&1 || fail "python3 is not on PATH"
command -v curl >/dev/null 2>&1 || fail "curl is not on PATH"
T=$(mktemp -d); SPID=
trap 'if [ -n "$SPID" ]; then kill "$SPID" 2>/dev/null; wait "$SPID" 2>/dev/null; fi; rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; export MOCHI_DISK_FLOOR

mkdir -p "$T/S/src" || fail "mkdir"
i=0; while [ $i -lt 30 ]; do i=$((i+1)); printf 'f%s a\nf%s b\n' $i $i > "$T/S/src/f$i.txt"; done
printf 'def b():\n    return 2\n' > "$T/S/src/lib.py"
cd "$T/S" || fail "cd"
checked_store "$M" . src || exit 2
# two heads that both wrote lib.py, then the join that carries their open conflict: the
# only way to make a base whose view the producer cannot build (a landing writes one side)
LOG=1
start_daemon() {
  PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || fail "no free port"
  URL=http://127.0.0.1:$PORT
  ("$D" serve --port "$PORT") > "$T/daemon.$LOG.log" 2>&1 & SPID=$!
  i=0; while [ $i -lt 600 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
  grep -aq "ready on" "$T/daemon.$LOG.log" 2>/dev/null || fail "the daemon did not come up"
}
stop_daemon() { kill "$SPID" 2>/dev/null; wait "$SPID" 2>/dev/null; SPID=; rm -f .mochi/lock; }
code_of() { curl -s -o /dev/null -w '%{http_code}' --max-time 300 "$URL/api/cli/basis/$1"; }

start_daemon
for i in 1 2 3 4; do
  [ "$(code_of 2)" = 409 ] || fail "unknown base returned a basis"
done
[ "$(grep -ac 'unobtainable for base=2; reason=not-on-main' "$T/daemon.1.log")" = 4 ] ||
  fail "a not-on-main result was memoized"
mkdir "$T/client"
(cd "$T/client" && "$M" workspace new writer --base 1 --remote "$URL" &&
 echo new >ws/writer/f1.txt && "$M" land writer --remote "$URL") || fail "writer"
[ "$(code_of 2)" = 200 ] || fail "stale negative after publish"
stop_daemon
LOG=2
start_daemon
[ "$(code_of 2)" = 200 ] || fail "stale negative on restart"
[ "$(code_of 3)" = 409 ] || fail "unknown base accepted on restart"
echo "negative memo: ok"
