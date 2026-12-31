#!/bin/sh
# Refusing to move past a pending read leaves the checked store untouched.
. "$(dirname "$0")/../checked_store.sh"
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
cd "$T" || exit 1
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src A Bu
printf 'g1\ng2\n' > S/src/g.txt
printf 'h\n' > S/src/d_h.txt
checked_store "$M" "S" "S/src" || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

$M workspace new a --base 1 --remote $URL >/dev/null 2>&1 || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"

printf 'g.txt\n' > Bu/ws/b/.mochi/reads
printf 'g1\ng2\nfrom-a\n' > ws/a/g.txt
$M land --agent a --intent "a lands" a --remote $URL >/dev/null || fail "land a"

before=$(cksum S/.mochi/objects); beforelog=$(cksum S/.mochi/log)
out=$(cd Bu && $M refresh b --remote $URL 2>&1); rc=$?
after=$(cksum S/.mochi/objects); afterlog=$(cksum S/.mochi/log)

echo "refresh exit=$rc"
echo "$out" | sed 's/^/  | /'
echo "objects $before -> $after B, log $beforelog -> $afterlog B"

case "$out" in *refused*) ;; *) fail "the refresh did not refuse; fixture no longer reproduces" ;; esac
[ "$rc" = 1 ] || fail "expected exit 1 (refused), got $rc"
if [ "$before" != "$after" ] || [ "$beforelog" != "$afterlog" ]; then
  echo "REPRODUCED: a refusal (exit 1) appended to the store"
  exit 1
fi
cmp Bu/ws/b/g.txt S/src/g.txt || fail "workspace changed"
[ "$(cat Bu/ws/b/.mochi/base)" = 1 ] || fail "base changed"
echo "ok: the refusal changed nothing"
exit 0
