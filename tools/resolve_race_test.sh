#!/bin/sh
# C27-R-resolve-race: a resolve refused only because `main` moved under the workspace is
# refreshed and sent again once (Main.resolveRaceRetry, Mochi/Remote/ResolveRetry.lean).
#
# The race: the resolving change reads files `main` changed between the workspace's base and
# the head it lands onto, so the LANDING comes out flagged stale (exit 3) and
# ResolveAtomic.guard refuses the whole resolve -- although the item it names does close. On
# the fleet `main` takes a landing every minute or two, so the window between `mochi refresh`
# and `mochi resolve` is usually enough for this, and the resolve had to be re-sent by hand.
#
# Two arms, so the test is not vacuous:
#   MOCHI_RESOLVE_RETRY=0  the refusal still happens, nothing lands (what head did)
#   default                the client refreshes, re-sends once, and the resolve lands
# Usage: tools/resolve_race_test.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] && [ -x "$D" ] || { echo "resolve race: skipped (no binaries; lake build mochi mochid)"; exit 0; }
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
cd "$T" || exit 1
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src X Y Z
printf 'a0\n' > S/src/a.txt; printf 'b0\n' > S/src/b.txt; printf 'c0\n' > S/src/c.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done
for p in X:x Y:y Z:z; do d=${p%%:*}; w=${p##*:}
  (cd "$d" && $M workspace new "$w" --base 1 --remote $URL >/dev/null 2>&1) || fail "ws $w"
done

# y writes b.txt (change 2); x read b.txt at base 1 and lands a.txt, so x's landing is
# flagged stale on 2; x refreshes, so its base has seen y's write
printf 'b-from-y\n' > Y/ws/y/b.txt
(cd Y && $M land --agent y --intent "y writes b" y --remote $URL >/dev/null) || fail "land y"
printf 'a-from-x\n' > X/ws/x/a.txt
(cd X && $M land --agent x --intent "x writes a, read b" --read b.txt x --remote $URL >/dev/null 2>&1)
(cd X && $M refresh x --remote $URL >/dev/null 2>&1) || fail "refresh x"
(cd X && $M conflicts --remote $URL 2>&1) | grep -q "^L3 flagged.*stale; open" \
  || fail "the setup did not leave L3 open on staleness"

# main moves past x's base with a clean change writing c.txt, which x's resolve reads
(cd Z && $M refresh z --remote $URL >/dev/null 2>&1)
printf 'c-from-z\n' > Z/ws/z/c.txt
(cd Z && $M land --agent z --intent "z writes c" z --remote $URL >/dev/null) || fail "land z"
base=$(cat X/ws/x/.mochi/base); head=$(cd X && $M log -n 1 --remote $URL | awk '{print $1}')
[ "$base" != "$head" ] || fail "the setup left the workspace at the head, so there is no race"

# arm 1: the old behaviour, by the switch
out0=$(cd X && MOCHI_RESOLVE_RETRY=0 $M resolve L3 --workspace x --read b.txt --read c.txt \
  --json --intent "x saw y's b" --remote $URL 2>&1)
echo "$out0" | grep -q '"committed":false' || fail "arm 1: the refusal is gone (expected it with the retry off)"
(cd X && $M conflicts --remote $URL 2>&1) | grep -q "^L3 flagged.*open" \
  || fail "arm 1: L3 closed although the resolve was refused"

# arm 2: the retry
out=$(cd X && $M resolve L3 --workspace x --read b.txt --read c.txt --json \
  --intent "x saw y's b" --remote $URL 2>&1)
echo "$out" | grep -q '"resolved":\["L3"\]' || fail "arm 2: the retried resolve did not close L3: $out"
echo "$out" | grep -q '"exit":0' || fail "arm 2: the retried resolve did not exit 0"
[ "$(echo "$out" | grep -c '"committed":false')" = 0 ] \
  || fail "arm 2: the refusal was printed as well as the retry's reply"
[ "$(echo "$out" | grep -c '"ok":')" = 1 ] || fail "arm 2: a --json caller got more than one object"
(cd X && $M conflicts --remote $URL 2>&1) | grep -q "^L3 flagged.*open" \
  && fail "arm 2: L3 is still open after a resolve that reported it resolved"

echo "resolve race: ok"
