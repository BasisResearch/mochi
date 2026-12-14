#!/bin/sh
# C27-R-table-land-gate: the mapped table planner plans a landing from a base that
# carries an open conflict the landing does not touch exactly as the routed machine
# does -- it lands, and the conflict stays open with every side intact.
#
# `mochid serve --footprint --hot` is the production-shaped mapped mode P3 is making
# the default (C27-S4-P0). Its land requests go through
# Remote.RdMachine.planTableLandU (Mochid.lean), that is
#   planTableLandU -> planNativeTableU -> UntouchedRd.tryLand -> patch / undecidedOf
# whose soundness (planTableLandU_sound, Foot/UntouchedPlan.lean) is stated against
# mkOfGTU, the post-1036 overlap-only planner. The planner it replaced,
# planTableLand (Foot/LandTable.lean), has its soundness stated against mkOfGT, the
# pre-1036 planner, which refuses every landing from a conflicted base. This pins
# that difference end to end, because no suite reached planTableLand(U) at all.
# Usage: tools/foot_table_conflict_test.sh   (after `lake build mochi mochid`)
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
$M init >/dev/null
$M snapshot --agent setup --intent "the store" ../src >/dev/null

for w in a b; do $M workspace new $w --base head >/dev/null; done
printf 'from a\n' > ws/a/sub/conf.txt
$M land a >/dev/null
printf 'from b\n' > ws/b/sub/conf.txt
set +e; $M land b >/dev/null 2>&1; set -e
cf=$($M conflicts 2>&1 || true)
printf '%s\n' "$cf" | grep -q "conflicted file: sub/conf.txt" || fail "no open conflict on sub/conf.txt: $cf"
# the inode the refusal must name, as mochi prints it ("F7 conflicted file: sub/conf.txt")
FID=$(printf '%s\n' "$cf" | sed -n 's/^\(F[0-9][0-9]*\) conflicted file: sub\/conf\.txt$/\1/p' | head -1)
[ -n "$FID" ] || fail "could not read the conflict's inode from: $cf"

# the mapped, provisional daemon: the mode whose land requests reach planTableLandU
(cd "$T/S" && exec $D serve --port $PORT --footprint --hot --plan-pool 2) > "$T/daemon.log" 2>&1 &
PID=$!
i=0
while [ $i -lt 900 ]; do grep -q "ready on" "$T/daemon.log" 2>/dev/null && break; sleep 0.1; i=$((i+1)); done
grep -q "ready on" "$T/daemon.log" || fail "the mapped daemon did not come up (port $PORT)"
grep -q "ready on.*footprint" "$T/daemon.log" || fail "the daemon did not come up mapped"

mkdir -p "$T/C"; cd "$T/C"

# sides SNAPSHOT-DIR: every side a checkout wrote, path and bytes.
# .mochi/conflicts/sub/conf.txt.<change>, one per writing change.
sides() { (cd "$1/.mochi/conflicts" && find . -type f | sort | while read -r f; do
  printf '%s\n' "$f"; cat "$f"; done); }

# 1. a landing that leaves the conflict alone: it must land.
$M workspace new ok --base head --remote $URL >/dev/null
[ -f ws/ok/sub/conf.txt ] || fail "the workspace did not get the conflicted file's side"
before=$(cat ws/ok/sub/conf.txt)
sides_before=$(sides ws/ok)
[ -n "$sides_before" ] || fail "the checkout wrote no sides under .mochi/conflicts"
printf 'one\ntwo\nthree\nfour\n' > ws/ok/top.txt
set +e; out=$($M land ok --remote $URL 2>&1); rc=$?; set -e
[ "$rc" = 0 ] || fail "a landing that leaves the conflict alone was refused (exit $rc): $out"

# 2. the conflict is still open, on the same inode, with every side unchanged.
cf2=$($M conflicts --remote $URL 2>&1 || true)
printf '%s\n' "$cf2" | grep -q "conflicted file: sub/conf.txt" ||
  fail "the landing settled the conflict instead of leaving it alone: $cf2"
printf '%s\n' "$cf2" | grep -q "^$FID conflicted file: sub/conf.txt$" ||
  fail "the conflict is no longer open on $FID: $cf2"
$M workspace new after --base head --remote $URL >/dev/null
[ "$(cat ws/after/sub/conf.txt)" = "$before" ] ||
  fail "the side a fresh checkout writes changed across the landing"
sides_after=$(sides ws/after)
[ "$sides_after" = "$sides_before" ] || fail "the sides a fresh checkout writes changed across the landing:
before: $sides_before
after:  $sides_after"
n=$( (cd ws/after/.mochi/conflicts && find . -type f | wc -l) )
[ "$n" -ge 2 ] || fail "a fresh checkout no longer writes both sides (got $n)"

# 3. a landing that does touch the conflicted path: still refused, still naming it.
$M workspace new touch --base head --remote $URL >/dev/null
printf 'from the workspace\n' > ws/touch/sub/conf.txt
set +e; out2=$($M land touch --remote $URL 2>&1); rc2=$?; set -e
[ "$rc2" = 0 ] && fail "a landing that overwrites the conflicted file was allowed: $out2"
printf '%s\n' "$out2" | grep -q "would settle without deciding about them" ||
  fail "the refusal is not the overlap gate's: $out2"
printf '%s\n' "$out2" | grep -q "sub/conf.txt" || fail "the refusal does not name sub/conf.txt: $out2"

echo "mapped table land on a conflicted base: ok"
