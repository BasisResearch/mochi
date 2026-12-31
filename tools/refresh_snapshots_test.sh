#!/bin/sh
# Remote refresh at head and behind, with an edit and with modes and a symlink in the tree:
# the result is a fresh checkout of the head with that edit, it is the same on both runs,
# and each run records the queries planner.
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
python3 "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$D" \
 --source "$T/src" --store "$T/seed" --env "$T/publication"
. "$T/publication"
(cd "$T/seed" &&
 "$M" workspace new maker --base head > /dev/null &&
 printf 'two\n' > ws/maker/a.txt &&
 chmod 644 ws/maker/run.sh &&
 "$M" land --agent maker --intent second maker > /dev/null &&
 printf 'three\n' > ws/maker/a.txt &&
 chmod 755 ws/maker/run.sh &&
 "$M" land --agent maker --intent third maker > /dev/null)
for behind in 0 2; do
 python3 "$R/tools/diag/c27-refresh-cache/run.py" \
  --before "$D" --after "$D" --client "$M" \
  --seed "$T/seed" --out "$T/$behind" \
  --pairs 1 --behind "$behind" --edit
 for run in before after; do
  grep -Eqx 'mochid: foot: refresh planner=queries flat=some [0-9]+' "$T/$behind/1-$run/daemon.log" || {
   echo "query planner selection was not recorded on the $run run" >&2
   exit 1
  }
 done
done
echo 'mismatches 0: head/historical, edit/read, modes/symlink; both runs on the queries planner'
