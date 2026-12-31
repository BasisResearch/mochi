#!/bin/sh
# A saved basis must never hide a forbidden file from the full source check.
. "$(dirname "$0")/fuzz/checked_store.sh"
set -u
R=$(cd "$(dirname "$0")/.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
PY=$(command -v python3)
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
TOK="so""rry"
bad=0

PORT=$($PY "$R/tools/remote/free_port.py") || fail "no port"
URL=http://127.0.0.1:$PORT

mkdir -p "$T/S/src" "$T/L/src" "$T/C"
printf 'theorem zero : 0 = 0 := rfl\n' > "$T/S/src/A.lean"
printf 'g0\n' > "$T/S/src/g.txt"
printf 'theorem one : 1 = 1 := by\n  rfl\n  all_goals %s\n' "$TOK" > "$T/S/src/D.lean"
checked_store "$M" "$T/S" "$T/S/src" || fail "seed S"
cp -R "$T/S/.mochi" "$T/L/" || fail "copy genesis"

echo tok > "$T/token"; export MOCHI_TOKEN=tok
(cd "$T/S" && exec "$D" serve --port $PORT --token-file ../token) > "$T/serve.log" 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd "$T/C" && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "remote workspace"
[ -f "$T/C/ws/a/.mochi/status-basis" ] || fail "the server primed no status-basis"

(cd "$T/L" && $M workspace new a --base 1 >/dev/null 2>&1) || fail "local workspace"
cp "$T/C/ws/a/.mochi/status-basis" "$T/L/ws/a/.mochi/status-basis"
cp "$T/C/ws/a/.mochi/remote" "$T/L/ws/a/.mochi/remote"
# the change writes g.txt only; D.lean is exactly what the base holds
printf 'g0\nunrelated\n' > "$T/L/ws/a/g.txt"

run() { (cd "$T/L" && $M land --agent a --intent "$1" a 2>&1); }

before=$(cksum "$T/L/.mochi/objects" "$T/L/.mochi/log")
out=$(run full); rc=$?
[ "$rc" = 1 ] && echo "$out" | grep -q 'text gate: D.lean' || fail "full check: $rc $out"
[ "$before" = "$(cksum "$T/L/.mochi/objects" "$T/L/.mochi/log")" ] || fail "refusal wrote"
printf 'theorem one : 1 = 1 := rfl\n' > "$T/L/ws/a/D.lean"
out=$(run repaired) || fail "repaired candidate: $out"
(cd "$T/L" && "$M" show g.txt) | cmp - "$T/L/ws/a/g.txt" || fail "lost unrelated edit"
echo "textgate_scope_test: PASS"
