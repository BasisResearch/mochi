#!/bin/sh
# An overlapping proposal stays private. Readers must preserve the accepted bytes.
. "$(dirname "$0")/fuzz/checked_store.sh"
set -eu
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi; D=$B/mochid
[ -x "$M" ] || { echo "SKIP: mochi not built"; exit 0; }
[ -x "$D" ] || { echo "SKIP: mochid not built"; exit 0; }
T=$(mktemp -d); PID=
cleanup() {
  if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || true; wait "$PID" 2>/dev/null || true; fi
  rm -rf "$T"
}
trap cleanup EXIT
fail() { echo "FAIL: $1"; [ -f "$T/daemon.log" ] && tail -20 "$T/daemon.log"; exit 1; }
PORT=$((27000 + $$ % 8000)); URL=http://127.0.0.1:$PORT

# A store whose sub/conf.txt is left conflicted on main. The conflict sits in a
# subdirectory so a landing's own edits (top.txt) can never be mistaken for touching
# it, and so the "names a path" half of the refusal has a path to name.
mkdir -p "$T/S" "$T/src/sub"
printf 'one\ntwo\nthree\n' > "$T/src/top.txt"
printf 'base\n' > "$T/src/sub/conf.txt"
cd "$T/S"
checked_store "$M" . ../src || exit 2

for w in a b; do $M workspace new $w --base head >/dev/null; done
printf 'from a\n' > ws/a/sub/conf.txt
$M land a >/dev/null
printf 'from b\n' > ws/b/sub/conf.txt
stale_proposal "$M" . b sub/conf.txt
(cd "$T/S" && exec $D serve --port $PORT --plan-pool 2) > "$T/daemon.log" 2>&1 &
PID=$!
i=0
while [ $i -lt 900 ]; do grep -q "ready on" "$T/daemon.log" 2>/dev/null && break; sleep 0.1; i=$((i+1)); done
grep -q "ready on" "$T/daemon.log" || fail "the mapped daemon did not come up (port $PORT)"
grep -q "ready on.*footprint" "$T/daemon.log" || fail "the daemon did not come up mapped"

mkdir -p "$T/C"; cd "$T/C"

# sides SNAPSHOT-DIR: every side a checkout wrote, path and bytes.
# .mochi/conflicts/sub/conf.txt.<change>, one per writing change.
"$M" workspace new ok --base head --remote "$URL"
cmp ../S/ws/a/sub/conf.txt ws/ok/sub/conf.txt
printf 'four\n' >>ws/ok/top.txt
"$M" land ok --remote "$URL"
"$M" workspace new after --base head --remote "$URL"
cmp ws/ok/top.txt ws/after/top.txt
cmp ../S/ws/a/sub/conf.txt ws/after/sub/conf.txt
"$M" proposal file "$proposal" sub/conf.txt | cmp - ../S/ws/b/sub/conf.txt
"$M" workspace new touch --base 1 --remote "$URL"
echo 'from the workspace' >ws/touch/sub/conf.txt
stale_proposal "$M" ../S touch sub/conf.txt --remote "$URL"
"$M" conflicts --remote "$URL" --json | grep -Fq '"open":[]'
echo "mapped table land after a rejected conflict: ok"
