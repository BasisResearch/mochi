#!/bin/sh
# C31-R-refresh-clears-untracked-exec: a refresh must not clear the exec bit on files under the
# build directories it is supposed to ignore.
#
# ROOT CAUSE, found after the bit went missing five times: `walkModes` builds a `find`
# expression, and `find` binds juxtaposition tighter than `-o`, so
#     find DIR -name .mochi -o -name .git -o -name .lake -o -name __pycache__ -prune -o ... -print
# attaches `-prune` to `__pycache__` ALONE. `.mochi`, `.git` and `.lake` matched but were never
# pruned, so find descended into them and every executable under `spec/.lake/build/bin` was
# observed as a workspace mode edit; the restore half then "restored" those untracked binaries
# to plain, i.e. chmod -x. Measured on a real worktree: the unparenthesised form observes 3
# files under .lake, the parenthesised form 0. That is also why each incident cleared a
# DIFFERENT set -- `-perm -u+x` only matches whatever happened to be executable at the time.
#
# The cost it caused: `run_all.sh` tests `[ ! -x "$RG_LF" ]` and reported "leanfacts did not
# build" when leanfacts was present and current but 644, so the whole suite refused to run and
# every deploy was wedged. The guard that now restores the bit in run_all.sh is a BAND-AID for
# that symptom; this test covers the cause.
# Usage: tools/fuzz/regress/refresh_keeps_untracked_exec.sh [MOCHI]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
fail_setup() { echo "setup: $1"; exit 2; }
[ -x "$M" ] || fail_setup "no mochi at $M (lake build mochi; check the exec bit)"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; export MOCHI_DISK_FLOOR

cd "$T" || fail_setup "cannot enter $T"
$M init >/dev/null 2>&1 || fail_setup "mochi init failed"
$M workspace new seed --base head >/dev/null 2>&1 || fail_setup "workspace new seed"
printf 'x\n' > ws/seed/a.txt
$M land --agent seed --intent "seed" seed >/dev/null 2>&1 || fail_setup "seed land"
N0=$($M log -n 1 | awk '{print $1}')
[ -n "$N0" ] || fail_setup "no seed change"

$M workspace new w --base "$N0" >/dev/null 2>&1 || fail_setup "workspace new w"
# Untracked build output, in each directory the walk is meant to ignore.
for d in spec/.lake/build/bin .git/hooks __pycache__; do
  mkdir -p "ws/w/$d" || fail_setup "cannot make ws/w/$d"
  printf '#!/bin/sh\necho hi\n' > "ws/w/$d/prog"
  chmod 755 "ws/w/$d/prog" || fail_setup "cannot chmod ws/w/$d/prog"
done
# A tracked executable too: its bit MUST be kept, so a fix cannot pass by ignoring modes wholesale.
printf '#!/bin/sh\necho tracked\n' > ws/w/run.sh
chmod 755 ws/w/run.sh
$M land --agent w --intent "a tracked executable" w >/dev/null 2>&1 || fail_setup "the tracked land failed"

# Main moves, so the refresh has something to do.
$M workspace new other --base "$($M log -n 1 | awk '{print $1}')" >/dev/null 2>&1 || fail_setup "workspace new other"
printf 'y\n' > ws/other/b.txt
$M land --agent other --intent "move main on a different path" other >/dev/null 2>&1 \
  || fail_setup "other land"

printf 'edited\n' > ws/w/a.txt
$M refresh w >"$T/refresh.log" 2>&1 || { tail -2 "$T/refresh.log"; fail_setup "the refresh failed"; }

rc=0
for d in spec/.lake/build/bin .git/hooks __pycache__; do
  if [ -x "ws/w/$d/prog" ]; then
    echo "ok: refresh kept the exec bit under $d"
  else
    echo "REPRODUCED: refresh cleared the exec bit on ws/w/$d/prog, which it is meant to ignore"
    rc=1
  fi
done
if [ -x "ws/w/run.sh" ]; then
  echo "ok: the tracked executable kept its bit"
else
  echo "REPRODUCED: the tracked executable LOST its bit; modes are not being applied at all"
  rc=1
fi

[ $rc -eq 0 ] && echo "refresh_keeps_untracked_exec: pass" || echo "refresh_keeps_untracked_exec: FAIL"
exit $rc
