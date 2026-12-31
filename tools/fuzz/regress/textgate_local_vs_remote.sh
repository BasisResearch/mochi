#!/bin/sh
# The same invalid edit must fail locally and over HTTP without writing.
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
TOK="so""rry"                       # not the literal token, so this file is not itself flagged

mkdir -p L/src S/src C
printf 'g0\n' > L/src/g.txt
checked_store "$M" "L" "L/src" || fail "seed L"
cp -R L/.mochi S/ || fail "copy genesis"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd L && $M workspace new a --base 1 >/dev/null 2>&1) || fail "ws L"
(cd C && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "ws C"
printf 'theorem one : 1 = 1 := by %s\n' "$TOK" > L/ws/a/D.lean
printf 'theorem one : 1 = 1 := by %s\n' "$TOK" > C/ws/a/D.lean

before=$(cksum L/.mochi/objects L/.mochi/log S/.mochi/objects S/.mochi/log)
lo=$(cd L && $M land --agent a --intent "a sorry" a 2>&1); lrc=$?
ro=$(cd C && $M land --agent a --intent "a sorry" a --remote $URL 2>&1); rrc=$?
echo "local  exit=$lrc"; echo "$lo" | sed 's/^/  | /'
echo "remote exit=$rrc"; echo "$ro" | sed 's/^/  | /'
echo "obligations, locally:"; (cd L && $M obligations 2>&1) | sed 's/^/  | /'

[ "$lrc" = 1 ] && [ "$rrc" = 1 ] || fail "both edits must be refused"
for out in "$lo" "$ro"; do
  printf '%s\n' "$out" | grep -q 'Lean text gate: D.lean' || fail "$out"
done
test "$before" = "$(cksum L/.mochi/objects L/.mochi/log S/.mochi/objects S/.mochi/log)" || fail "refusal wrote"
# Rejection keeps D.lean private. Remove the bad edit before submitting only g.txt.
rm L/ws/a/D.lean C/ws/a/D.lean || fail "workspace lost rejected file"
echo unrelated >>L/ws/a/g.txt
echo unrelated >>C/ws/a/g.txt
(cd L && "$M" land a) || fail "local edit"
(cd C && "$M" land a --remote "$URL") || fail "remote edit"
cmp L/.mochi/objects S/.mochi/objects && cmp L/.mochi/log S/.mochi/log || fail "stores differ"
echo "local and remote text checks agree"
