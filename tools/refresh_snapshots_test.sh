#!/bin/sh
# Exact RPC/workspace parity of mapped and loaded refresh, at head and behind, with an
# edit and with modes and a symlink in the tree.
#
# It used to read "with the past-safe refresh reader disabled/enabled": the `--before` and
# `--after` daemons were the same binary and the difference was MOCHID_REFRESH_SNAPSHOTS,
# one of the four switches change 2118 removed ("Remove the four switches that could turn
# the fast daemon paths off"). There is no disabled side any more -- Mochid.lean hard-codes
# `planner=queries` where it used to print `planner={strategy}` -- so the assertion that one
# run selected `planner=tree` could never hold again, and this gate had been RED on main
# from 2118 until 2026-12-25, unnoticed because the per-head suite could not run at all
# (SPEED-suite-gate-never-passed). Verified by bisection: it PASSES at 2117 and FAILS at
# 2118. What is still worth asserting is that the line is emitted and names the queries
# planner, on both runs, and the byte-for-byte mapped/loaded parity below, which is the
# substance of the case and never depended on the switch.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
B=$R/spec/.lake/build/bin
M=${MOCHI_REFRESH_TEST_MOCHI:-$B/mochi}
D=${MOCHI_REFRESH_TEST_MOCHID:-$B/mochid}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT HUP INT TERM
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHID_FOOTPRINT MOCHI_MAPPED
export MOCHI_AUTO_UPGRADE=0 MOCHI_TEST_EXPORT=0 LEAN_NUM_THREADS=6 MOCHI_LEAN_THREADS=6
mkdir "$T/seed" "$T/src"
printf 'base read marker\n' > "$T/src/README.md"
printf 'one\n' > "$T/src/a.txt"
printf '#!/bin/sh\nexit 0\n' > "$T/src/run.sh"
chmod 755 "$T/src/run.sh"
ln -s a.txt "$T/src/link"
(cd "$T/seed" &&
 "$M" init > /dev/null &&
 "$M" snapshot --agent setup ../src > /dev/null &&
 # The initial mode companion is itself a change. Start on the sole head.
 "$M" workspace new maker --base head > /dev/null &&
 printf 'two\n' > ws/maker/a.txt &&
 chmod 644 ws/maker/run.sh &&
 "$M" land --agent maker --intent second maker > /dev/null &&
 printf 'three\n' > ws/maker/a.txt &&
 chmod 755 ws/maker/run.sh &&
 "$M" land --agent maker --intent third maker > /dev/null)
for mode in mapped loaded; do
 for behind in 0 2; do
  python3 "$R/tools/diag/c27-refresh-cache/run.py" \
   --before "$D" --after "$D" --client "$M" \
   --seed "$T/seed" --out "$T/$mode-$behind" --mode "$mode" \
   --pairs 1 --behind "$behind" --edit --compare-snapshots
 done
done
for behind in 0 2; do
 grep -Eqx 'mochid: foot: refresh planner=queries flat=some [0-9]+' "$T/mapped-$behind/1-before/daemon.log" || {
  echo 'planner selection was not recorded on the before run' >&2
  exit 1
 }
 grep -Eqx 'mochid: foot: refresh planner=queries flat=some [0-9]+' "$T/mapped-$behind/1-after/daemon.log" || {
  echo 'query planner selection was not recorded' >&2
  exit 1
 }
done
for behind in 0 2; do
 for name in reply.json stderr.txt manifest.json metadata.json; do
  cmp "$T/mapped-$behind/1-after/$name" "$T/loaded-$behind/1-after/$name"
 done
done
echo 'mismatches 0: mapped/loaded, head/historical, edit/read, modes/symlink; both runs on the queries planner'
