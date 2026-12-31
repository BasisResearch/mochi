#!/bin/sh
# An overlapping proposal stays private. Readers must preserve the accepted bytes.
. "$(dirname "$0")/fuzz/checked_store.sh"
set -eu
R=$(cd "$(dirname "$0")/.." && pwd); M=$R/spec/.lake/build/bin/mochi
[ -x "$M" ] || { echo "SKIP: mochi not built"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }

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
$M workspace new w --base head >/dev/null
cmp ws/a/sub/conf.txt ws/w/sub/conf.txt
# The answer, from the loaded reader: must match it byte for byte.
$M workspace status w > "$T/loaded.out" 2>&1 \
  || fail "loaded status failed: $(cat "$T/loaded.out")"
grep -q "sub/conf.txt" "$T/loaded.out" && fail "spurious edit"

rm -f .mochi/footprint/flat-parent .mochi/footprint/flat-parent-stamp-v2
for n in 1 2; do
  $M workspace status w > "$T/mapped$n.out" 2>&1 \
    || fail "mapped status run $n failed: $(cat "$T/mapped$n.out")"
  cmp -s "$T/loaded.out" "$T/mapped$n.out" || {
    echo "--- loaded:";  cat "$T/loaded.out"
    echo "--- mapped (run $n):"; cat "$T/mapped$n.out"
    fail "mapped status run $n does not match the loaded status"
  }
  # the specific shape of the bug, named so a failure reads as itself
  if grep -q "M sub/conf.txt" "$T/mapped$n.out"; then
    fail "run $n reports the conflicted file as a modified (empty) file"
  fi
  [ -s .mochi/footprint/flat-parent ] \
    || fail "run $n left no flat prefix table, so run 2 would not read one back"
done

echo "flat prefix table: read back and matching loaded"
