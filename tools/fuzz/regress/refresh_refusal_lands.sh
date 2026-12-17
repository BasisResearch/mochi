#!/bin/sh
# Regression: a `mochi refresh` that REFUSES (exit 1) has already landed a merge
# change on main.  The reply's last line is "refresh refused: ..." and the exit
# code is 1, so an agent reads "nothing happened"; in fact main grew a change and
# its frontier moved.  This is C27-R-bug-audit's S1 (`refusal_has_no_effect`)
# failing in the real binary, for `refresh`.
#
# Found by tools/fuzz/mochifuzz.py (seed 4), shrunk to 7 steps.
# Usage: tools/fuzz/regress/refresh_refusal_lands.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
cd "$T" || exit 1
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src A Bu
printf 'g1\ng2\n' > S/src/g.txt
printf 'h\n' > S/src/d_h.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

$M workspace new a --base 1 --remote $URL >/dev/null 2>&1 || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"
# b lands first, cleanly: main now has change 2
(cd Bu && $M land --agent b --intent "b lands" b --remote $URL >/dev/null) || fail "land b"
# b declares it read g.txt since that landing
printf 'g.txt\n' > Bu/ws/b/.mochi/reads
# a lands a change to g.txt from the same base 1: main now has two heads
printf 'g1\ng2\nfrom-a\n' > ws/a/g.txt
$M land --agent a --intent "a lands" a --remote $URL >/dev/null || fail "land a"

before=$(wc -c < S/.mochi/objects); beforelog=$(wc -c < S/.mochi/log)
out=$(cd Bu && $M refresh b --remote $URL 2>&1); rc=$?
after=$(wc -c < S/.mochi/objects); afterlog=$(wc -c < S/.mochi/log)

echo "refresh exit=$rc"
echo "$out" | sed 's/^/  | /'
echo "objects $before -> $after B, log $beforelog -> $afterlog B"

case "$out" in *refused*) ;; *) fail "the refresh did not refuse; fixture no longer reproduces" ;; esac
[ "$rc" = 1 ] || fail "expected exit 1 (refused), got $rc"
if [ "$before" != "$after" ] || [ "$beforelog" != "$afterlog" ]; then
  echo "REPRODUCED: a refusal (exit 1) appended to the store"
  exit 1
fi
echo "ok: the refusal changed nothing"
exit 0
