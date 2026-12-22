#!/bin/sh
# Exact RPC/workspace parity with the past-safe refresh reader disabled/enabled.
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
 grep -Eqx 'mochid: foot: refresh planner=tree flat=some [0-9]+' "$T/mapped-$behind/1-before/daemon.log" || {
  echo 'tree planner selection was not recorded' >&2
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
echo 'mismatches 0: query reader off/on and mapped/loaded, head/historical, edit/read, modes/symlink'
