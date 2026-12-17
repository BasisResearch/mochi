#!/bin/sh
# `scope written` (C31-R-textgate-scope), end to end on a local store: with the
# opt-in and a recorded base, the local text gate reads the files the change
# writes, so a landing of an unrelated edit is not refused for a file it never
# touches; with the default it is refused, as the box refuses it today
# (tools/fuzz/regress/textgate_local_vs_remote.sh, item 1).
#
# The base dictionary is the one `status` keeps, `WS/.mochi/status-basis`, which
# only a server writes, so this test serves a store to prime it and then lands
# locally against a store seeded with the same change.
# Usage: tools/textgate_scope_test.sh [MOCHI] [MOCHID]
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

# One seed, two stores with the same change 1: S is served (to prime the base
# dictionary), L is landed into locally. `snapshot` is not gated, which is how
# the fixture gets a file the gate would refuse into a change at all.
mkdir -p "$T/S/src" "$T/L/src" "$T/C"
printf 'theorem zero : 0 = 0 := rfl\n' > "$T/S/src/A.lean"
printf 'g0\n' > "$T/S/src/g.txt"
printf 'theorem one : 1 = 1 := by\n  rfl\n  all_goals %s\n' "$TOK" > "$T/S/src/D.lean"
cp -R "$T/S/src/." "$T/L/src/"
(cd "$T/S" && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed S"
(cd "$T/L" && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed L"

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

run() { (cd "$T/L" && $M land --agent a --intent "$1" --no-mapped a 2>&1); }

echo "1. the default reads every supplied file"
rm -f "$T/L/.mochi/textgate"
out=$(run default); rc=$?
case "$out" in
  *"text gate"*) echo "  ok: refused for D.lean, which the change does not write (exit $rc)" ;;
  *) echo "FAIL: the default did not refuse: exit $rc: $out"; bad=1 ;;
esac

echo "2. scope written reads the files the change writes"
printf 'scope written\n' > "$T/L/.mochi/textgate"
out=$(run scoped); rc=$?
case "$out" in
  *landed*) echo "  ok: the unrelated edit landed (exit $rc)" ;;
  *) echo "FAIL: scope written refused an unrelated edit: exit $rc: $out"; bad=1 ;;
esac

echo "3. scope written still refuses a file the change does write"
(cd "$T/L" && $M workspace new b --base 1 >/dev/null 2>&1) || fail "workspace b"
cp "$T/C/ws/a/.mochi/status-basis" "$T/L/ws/b/.mochi/status-basis"
cp "$T/C/ws/a/.mochi/remote" "$T/L/ws/b/.mochi/remote"
printf 'theorem two : 2 = 2 := by\n  rfl\n  all_goals %s\n' "$TOK" > "$T/L/ws/b/E.lean"
out=$(cd "$T/L" && $M land --agent b --intent written --no-mapped b 2>&1); rc=$?
case "$out" in
  *"text gate"*) echo "  ok: refused for E.lean, which the change writes (exit $rc)" ;;
  *) echo "FAIL: scope written passed a written bad file: exit $rc: $out"; bad=1 ;;
esac

[ "$bad" = 0 ] && echo "textgate_scope_test: PASS"
exit $bad
