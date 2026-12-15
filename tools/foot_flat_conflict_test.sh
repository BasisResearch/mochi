#!/bin/sh
# C31-G7-flat-saved-negative: the persisted flat prefix table must not turn a file
# with NO flattening into an EMPTY file.
#
# `Foot.buildFlatTab` omits a file whose flatten is refused -- a file conflicted on
# main. The first persisted format (change 1260) wrote a row for every live file
# with a bare `List Nat` and read it back with `(fp.m[f]?).getD []`, so the omission
# came back as `some []`: `workspace status` reported "1 changed, M sub/conf.txt"
# where the answer is that the file is conflicted on main and nothing is changed.
# codex-s4p5 found the same thing from the producer side with a native round trip.
# Change 1300 made the payload `Option (List Nat)`; this pins it.
#
# It has to go through the table TWICE. The first `--mapped` status builds and
# writes `.mochi/footprint/flat-parent`; the second READS IT BACK, and the read-back
# is where the bug was. A single run never touches the decoder.
# Usage: tools/foot_flat_conflict_test.sh   (after `lake build mochi`)
set -eu
R=$(cd "$(dirname "$0")/.." && pwd); M=$R/spec/.lake/build/bin/mochi
[ -x "$M" ] || { echo "SKIP: mochi not built"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }

# A store whose sub/conf.txt is conflicted on main, beside a plain file so the
# report has both kinds in it.
mkdir -p "$T/S" "$T/src/sub"
printf 'one\ntwo\nthree\n' > "$T/src/top.txt"
printf 'base\n' > "$T/src/sub/conf.txt"
cd "$T/S"
$M init >/dev/null
$M snapshot --agent setup --intent "the store" ../src >/dev/null
for w in a b; do $M workspace new $w --base head >/dev/null; done
printf 'from a\n' > ws/a/sub/conf.txt
$M land a >/dev/null
printf 'from b\n' > ws/b/sub/conf.txt
set +e; $M land b >/dev/null 2>&1; set -e
$M conflicts 2>&1 | grep -q "conflicted file: sub/conf.txt" \
  || fail "the fixture has no open conflict on sub/conf.txt"

$M workspace new w --base head >/dev/null
[ -f ws/w/sub/conf.txt ] || fail "the workspace did not get the conflicted file's side"

# The answer, from the loaded reader: --mapped must match it byte for byte.
$M --no-mapped workspace status w > "$T/loaded.out" 2>&1 \
  || fail "loaded status failed: $(cat "$T/loaded.out")"
grep -q "conflicted on main: sub/conf.txt" "$T/loaded.out" \
  || fail "the loaded status does not report sub/conf.txt conflicted: $(cat "$T/loaded.out")"

rm -f .mochi/footprint/flat-parent .mochi/footprint/flat-parent-stamp-v2
for n in 1 2; do
  $M workspace status w --mapped > "$T/mapped$n.out" 2>&1 \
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

# Not vacuous: run 2 must have decoded a table that run 1 wrote, and that table
# must carry the conflicted file as a row with no ids rather than drop it.
bytes=$(wc -c < .mochi/footprint/flat-parent)
[ "$bytes" -gt 0 ] || fail "the flat prefix table is empty"
# the table names every live file: dropping the negative row loses it from the
# listing, which `status` needs for the "conflicted on main" line above
grep -q "sub/conf.txt" "$T/mapped2.out" \
  || fail "the table's listing lost the conflicted file"

echo "flat prefix table on a conflicted file: ok ($bytes bytes, read back and matching loaded)"
