#!/bin/sh
# A checked change records both bytes and modes. Replay must preserve both.
. "$(dirname "$0")/../checked_store.sh"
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
    _t=$(find "ws/$_l" -type f -not -path '*/.mochi/*' -printf '%P\n' 2>/dev/null \
           | sort | (cd "ws/$_l" && xargs sha256sum) | sha256sum | cut -c1-16)
    echo "head=$_h modes=$_m tree=$_t exe=$_e" )
}

replays_same() { # replays_same STOREDIR NAME
  _s=$1; _n=$2
  _before=$(state_of "$_s" "before_$_n") || fail "$_n: the store would not check out before recover"
  case "$_before" in *"exe=0"*) fail "$_n: no mode is set in the head view, so the replay check is vacuous" ;; esac
  ( cd "$_s" && $M recover >/dev/null 2>&1 ) || fail "$_n: recover failed"
  _after=$(state_of "$_s" "after_$_n") || fail "$_n: the store would not check out after recover"
  echo "  $_n before recover: $_before"
  echo "  $_n after  recover: $_after"
  [ "$_before" = "$_after" ] || { echo "REPRODUCED: replaying $_n's records did not give the same state."
                                  echo "  A checked edit with modes no longer replays to what it was."
                                  exit 1; }
}

# ---- the fixture: a real landing and its real companion ----
mkdir -p "$T/F/src" || fail mkdir
printf 'echo hi\n' > "$T/F/src/s.sh"
printf 'plain\n' > "$T/F/src/p.txt"
cd "$T/F" || fail cd
checked_store "$M" . src || exit 2
$M workspace new w --base head >/dev/null 2>&1 || fail "workspace"
chmod +x ws/w/s.sh || fail chmod
printf 'echo hi\necho more\n' > ws/w/s.sh
$M land --agent x --intent "content and an exec bit" w >/dev/null 2>&1 || fail "land"
HEAD=$($M log -n 1 | awk '{print $1}')
[ "$HEAD" = 2 ] || fail "expected one checked revision with the new bytes and mode"
replays_same "$T/F" fixture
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

[ "$H2" = 3 ] || fail "second edit was not admitted exactly once"
cmp ws/w/s.sh ws/after/s.sh || fail "wrong bytes after the second landing"
replays_same "$T/F" second
