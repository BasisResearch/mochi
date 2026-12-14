#!/bin/sh
# C27-R-foot-land-gate: the land planner on a footprint plans a landing from a base
# that carries an open conflict the landing does not touch exactly as the planner on
# the loaded state does. Before Foot/Land.lean's U twins (landWithOnFU ... planLandFU)
# the footprint side still carried the pre-1036 gate, so it refused while the loaded
# side landed, and footcheck_p4 reported a mismatch on every case.
# Usage: tools/foot_land_conflict_test.sh   (after `lake build mochi footcheck_p4`)
set -e
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
M=$B/mochi; FC=$B/footcheck_p4
[ -x "$M" ] || { echo "SKIP: mochi not built"; exit 0; }
[ -x "$FC" ] || { echo "SKIP: footcheck_p4 not built"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }

# The conflicted file sits in a subdirectory on purpose: footcheck_p4's `editOne`
# only edits single-component paths, so every case it builds writes top.txt and
# never sub/conf.txt. The landing therefore never touches the conflict's path.
mkdir -p src/sub
printf 'one\ntwo\nthree\n' > src/top.txt
printf 'base\n' > src/sub/conf.txt
$M init >/dev/null
$M snapshot --agent setup src >/dev/null

# two landings that conflict on sub/conf.txt; main keeps it open
for w in a b; do $M workspace new $w --base head >/dev/null; done
printf 'from a\n' > ws/a/sub/conf.txt
$M land a >/dev/null
printf 'from b\n' > ws/b/sub/conf.txt
set +e; $M land b >/dev/null 2>&1; set -e
set +e; cf=$($M conflicts 2>&1); set -e
printf '%s\n' "$cf" | grep -q "conflicted file: sub/conf.txt" || fail "no open conflict on sub/conf.txt: $cf"

# a workspace on that main: its base carries the conflict, and it holds the first side
$M workspace new ok --base head >/dev/null
[ -f ws/ok/sub/conf.txt ] || fail "the workspace did not get the conflicted file's side"

set +e; out=$($FC . ws/ok 2>&1); rc=$?; set -e
printf '%s\n' "$out" | grep -q "mismatches 0" || {
  printf '%s\n' "$out" | tail -25
  fail "the footprint plan and the loaded plan disagree on a conflicted base"; }
[ "$rc" = 0 ] || fail "footcheck_p4 exit $rc"
printf '%s\n' "$out" | grep -q "cases 3" || fail "expected three cases"
echo "foot land on a conflicted base: ok"
