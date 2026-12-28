#!/bin/sh
# C31-R-modes-fold, the lead's condition (1): records ALREADY ON DISK that hold a landing
# plus its `.chmods` mode companion must still replay to the same state once the fold stops
# writing that second change. Proved by replaying them, not by argument.
#
# `mochi recover` rewrites objects and log from their own frames, so a round trip through it
# re-reads every record this store holds. If a companion's chmod edits were to stop being
# readable, or to read differently, the head view's modes would move -- and the modes are
# exactly what a companion wrote. Today only `FState.doChmods` emits chmod edits, so a
# non-empty mode set in the head view IS evidence of companion records in the store.
#
# The fixture half lands a real pair (a landing plus its "(file modes)" companion) and
# replays it, and runs everywhere in seconds. The production half replays a real store when
# MOCHI_REPLAY_STORE names one -- on vibux that is ~/mochi-host/srv/mochi -- and is skipped
# otherwise, as cove_concurrent_land_ooms.sh skips without its seed.
# Usage: tools/fuzz/regress/modes_companion_replay.sh [MOCHI]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
fail() { echo "setup: $1"; exit 2; }
[ -x "$M" ] || fail "no mochi at $M"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; export MOCHI_DISK_FLOOR

# The state a store presents: its head, the modes of the head view, and the bytes of every
# file in it. A companion's whole effect is in the second of those.
state_of() { # state_of STOREDIR LABEL -> prints "head=N modes=SHA tree=SHA exe=N"
  _s=$1; _l=$2
  ( cd "$_s" || exit 2
    _h=$($M log -n 1 2>/dev/null | awk '{print $1}')
    $M workspace new "$_l" --base head >/dev/null 2>&1 || exit 3
    _m=$(sort "ws/$_l/.mochi/modes" 2>/dev/null | sha256sum | cut -c1-16)
    _e=$(grep -c '^exe' "ws/$_l/.mochi/modes" 2>/dev/null || echo 0)
    _t=$(find "ws/$_l" -type f -not -path '*/.mochi/*' -printf '%P %s\n' 2>/dev/null \
           | sort | sha256sum | cut -c1-16)
    echo "head=$_h modes=$_m tree=$_t exe=$_e" )
}

replays_same() { # replays_same STOREDIR NAME
  _s=$1; _n=$2
  _before=$(state_of "$_s" "before_$_n") || fail "$_n: the store would not check out before recover"
  case "$_before" in *"exe=0"*) fail "$_n: no mode is set in the head view, so this store holds no companion records to replay" ;; esac
  ( cd "$_s" && $M recover >/dev/null 2>&1 ) || fail "$_n: recover failed"
  _after=$(state_of "$_s" "after_$_n") || fail "$_n: the store would not check out after recover"
  echo "  $_n before recover: $_before"
  echo "  $_n after  recover: $_after"
  [ "$_before" = "$_after" ] || { echo "REPRODUCED: replaying $_n's records did not give the same state."
                                  echo "  A landing plus its .chmods companion no longer replays to what it was."
                                  exit 1; }
}

# ---- the fixture: a real landing and its real companion ----
mkdir -p "$T/F/src" || fail mkdir
printf 'echo hi\n' > "$T/F/src/s.sh"
printf 'plain\n' > "$T/F/src/p.txt"
cd "$T/F" || fail cd
$M init >/dev/null 2>&1 || fail "init"
$M snapshot --agent setup --intent "the store" src >/dev/null 2>&1 || fail "seed snapshot"
$M workspace new w --base head >/dev/null 2>&1 || fail "workspace"
chmod +x ws/w/s.sh || fail chmod
printf 'echo hi\necho more\n' > ws/w/s.sh
$M land --agent x --intent "content and an exec bit" w >/dev/null 2>&1 || fail "land"
HEAD=$($M log -n 1 | awk '{print $1}')
[ "$HEAD" -ge 3 ] 2>/dev/null \
  || fail "the landing emitted $((HEAD - 1)) change(s), so there is no companion in this fixture"
echo "fixture: a landing and its mode companion are changes 2 and $HEAD"
replays_same "$T/F" fixture
echo "ok: the fixture's landing-plus-companion records replay to the same state"

# C31-R-exec-bit-cleared (fastlane): the modes path must only carry paths the walk KEEPS.
# fastlane measured all six binaries under spec/.lake/build/bin going to 644 in the same
# nanosecond an agent:refresh completed -- a directory-wide chmod during refresh's mode
# restore, over build output the walk prunes. That is the restore half; the half folded
# here is which CHANGE a landing's mode ops go into. This asserts the landing half cannot
# be a source of it: an executable under a PRUNED directory (Main.lean prunes .mochi, .git
# and .lake by name) must reach neither the store's modes nor its tree. Every other file in
# a workspace is tracked -- Mochi has no untracked-but-present state -- so the pruned
# directories are exactly the paths a mode op must never name.
cd "$T/F" || fail "cd"
mkdir -p ws/w/.lake/build/bin || fail "mkdir pruned"
printf 'binary\n' > ws/w/.lake/build/bin/tool
chmod +x ws/w/.lake/build/bin/tool || fail "chmod pruned"
printf 'echo hi\necho again\n' > ws/w/s.sh
$M land --agent x --intent "a content change with an exe under .lake beside it" w >/dev/null 2>&1
H2=$($M log -n 1 | awk '{print $1}')
$M workspace new after --base head >/dev/null 2>&1 || fail "checkout after the second landing"
if grep -aq "\.lake" ws/after/.mochi/modes 2>/dev/null; then
  echo "REPRODUCED: a landing recorded a mode for a path under a pruned directory"
  echo "  (.lake/build/bin/tool reached the store's modes at change $H2)"
  exit 1
fi
[ -e ws/after/.lake/build/bin/tool ] && { echo "REPRODUCED: a pruned path was landed into the tree"; exit 1; }
echo "ok: an executable under .lake reached neither the store's modes nor its tree"

# ---- the production half, when a real store is named ----
if [ -n "${MOCHI_REPLAY_STORE:-}" ] && [ -f "${MOCHI_REPLAY_STORE}/.mochi/objects" ]; then
  mkdir -p "$T/P/.mochi" || fail mkdir
  cp "${MOCHI_REPLAY_STORE}/.mochi/objects" "${MOCHI_REPLAY_STORE}/.mochi/log" "$T/P/.mochi/" \
    || fail "could not copy the store named by MOCHI_REPLAY_STORE (it is only ever read)"
  echo "production: replaying a copy of ${MOCHI_REPLAY_STORE}"
  replays_same "$T/P" production
  echo "ok: a real store's landing-plus-companion records replay to the same state"
else
  echo "skipped the production half: set MOCHI_REPLAY_STORE to a store directory to run it"
fi
exit 0
