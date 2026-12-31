#!/bin/sh
# A conflicting private edit must survive a refused refresh. No store writes.
. "$(dirname "$0")/../checked_store.sh"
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

mkdir -p S/src A Bu Cu
printf 'f1\nf2\n' > S/src/f.txt
printf 'g1\n' > S/src/g.txt
checked_store "$M" "S" "S/src" || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

# a and b both change f.txt from base 1: b's landing is flagged, main keeps an
# open file conflict that nobody else made, and main has two heads
(cd A  && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"
printf 'f1\nfrom-a\n' > A/ws/a/f.txt
printf 'f1\nfrom-b\n' > Bu/ws/b/f.txt
(cd A  && $M land --agent a --intent "a changes f" a --remote $URL >/dev/null) || fail "land a"
(cd Bu && stale_proposal "$M" ../S b f.txt --remote "$URL") || fail "stale submit"
before=$(cksum S/.mochi/objects S/.mochi/log)
out=$(cd Bu && "$M" refresh b --json --remote "$URL"); rc=$?
[ "$rc" = 3 ] && echo "$out" | grep -Fq '"conflicts":["f.txt"]' || fail "refresh: $rc $out"
test "$before" = "$(cksum S/.mochi/objects S/.mochi/log)" || fail "refusal wrote"
test "$(cat Bu/ws/b/.mochi/base)" = 1 || fail "base changed"
grep -qx from-b Bu/ws/b/f.txt || fail "lost workspace edit"
(cd Cu && "$M" workspace new c --base head --remote "$URL") || fail "checkout"
cmp A/ws/a/f.txt Cu/ws/c/f.txt || fail "main changed"
echo "refresh conflict left store and workspace unchanged"
