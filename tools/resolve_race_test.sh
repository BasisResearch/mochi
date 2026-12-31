#!/bin/sh
# A stale proposal creates no public L item. Resolve cannot submit it after another move.
. "$(dirname "$0")/fuzz/checked_store.sh"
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
checked_store "$M" "S" "S/src" || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done
for p in X:x Y:y Z:z; do d=${p%%:*}; w=${p##*:}
  (cd "$d" && $M workspace new "$w" --base 1 --remote $URL >/dev/null 2>&1) || fail "ws $w"
done

echo b-from-y >Y/ws/y/b.txt
(cd Y && "$M" land y --remote "$URL") || fail "land y"
echo a-from-x >X/ws/x/a.txt
(cd X && stale_proposal "$M" ../S x a.txt --read b.txt --remote "$URL") || fail "stale x"
(cd X && "$M" refresh x --remote "$URL") || fail "refresh x"
(cd Z && "$M" refresh z --remote "$URL") || fail "refresh z"
echo c-from-z >Z/ws/z/c.txt
(cd Z && "$M" land z --remote "$URL") || fail "land z"
before=$(cksum S/.mochi/objects S/.mochi/log X/ws/x/a.txt X/ws/x/.mochi/base)
(cd X && "$M" resolve L3 --workspace x --read b.txt --read c.txt --json --remote "$URL") >reply; rc=$?
[ "$rc" = 1 ] || fail "resolve exit $rc"
[ "$before" = "$(cksum S/.mochi/objects S/.mochi/log X/ws/x/a.txt X/ws/x/.mochi/base)" ] || fail "resolve wrote"
python3 -c 'import json; r=json.load(open("reply")); assert r["committed"] is False and r["ok"] is False,r' || fail "reply"
echo "resolve race: ok"
