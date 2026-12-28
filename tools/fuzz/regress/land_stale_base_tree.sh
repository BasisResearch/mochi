#!/bin/sh
# C31-R-stale-base-tree: a land from a base behind head records a FORKED change whose tree
# carries the base's old copies of files the workspace never touched, and reports `flags: clean`
# while doing it. Main's head is fine -- the auto-join that follows merges both lanes correctly --
# but the numbered change itself is a tree that never existed on main, and the statement gate
# checks NUMBERED FRONTIER HEADS, so that tree is what it reads.
#
# This is not hypothetical: fastlane's 2189 is it. Landed from a base before host's 2186-2188,
# it changed two files and its tree dropped snapOnFolded_nil, landStoreFolded_nil,
# doSnapshotFolded_nil and CObj.withModeEdits_nil from three files the workspace never opened.
# The gate went RED with statements_changed=4 over content that never reached main's head, and
# `mochi show 2189` could not reveal it because show diffs against the WORKSPACE BASE.
#
# Two assertions, both currently FAILING, in the order they should be fixed:
#   1. the tree at the landed change keeps the newer copy of the untouched file
#   2. landing from a base behind head says something -- a stale or conflicted flag, or a refusal
# Usage: tools/fuzz/regress/land_stale_base_tree.sh [MOCHI]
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

# A seed holding two files. `b.txt` is the one nobody in the stale lane ever opens.
$M workspace new seed --base head >/dev/null 2>&1 || fail_setup "workspace new seed"
printf 'A1\n' > ws/seed/a.txt
printf 'B1\n' > ws/seed/b.txt
$M land --agent seed --intent "seed a and b" seed >/dev/null 2>&1 || fail_setup "seed land"
N0=$($M log -n 1 | awk '{print $1}')
[ -n "$N0" ] || fail_setup "no seed change"

# Lane one advances b.txt. After this, head is ahead of N0.
$M workspace new other --base "$N0" >/dev/null 2>&1 || fail_setup "workspace new other"
printf 'B2-newer\n' > ws/other/b.txt
$M land --agent other --intent "change b only" other >/dev/null 2>&1 || fail_setup "other land"
N1=$($M log -n 1 | awk '{print $1}')
[ "$N1" != "$N0" ] || fail_setup "b.txt landing did not advance the head"

# Lane two is STALE: still based on N0, and it only ever touches a.txt.
$M workspace new mine --base "$N0" >/dev/null 2>&1 || fail_setup "workspace new mine"
printf 'A2\n' > ws/mine/a.txt
LAND=$($M land --agent mine --intent "change a only, from a base behind head" mine 2>&1)
N2=$(printf '%s\n' "$LAND" | grep -oE 'change [0-9]+ landed' | grep -oE '[0-9]+' | head -1)

rc=0

# EITHER acceptable end state counts as fixed. The contract is "a land from a base behind head
# does not silently produce a tree that reverts an untouched file", and there are two honest
# ways to meet it, so the test must not hard-code one:
#   (a) the land REFUSES, and refreshing then landing gives a correct tree; or
#   (b) the land SUCCEEDS onto head, and its own tree is already correct.
# Written this way because the likely fix (making `headWorkspaceOn` record `.head st.frontier`
# so the existing, currently unreachable "main has moved" guard goes live) produces (a), and an
# earlier draft of this test asserted "the land reports staleness" -- which would have hit its
# own setup-failure path once that fix landed, i.e. gone red on a correct fix.
if [ -z "$N2" ]; then
  # (a) refused. The refusal has to be actionable: it must name the remedy, and the remedy
  # must then work while KEEPING the edit.
  if printf '%s\n' "$LAND" | grep -qiE 'refresh|stale|conflict|behind|has moved'; then
    echo "ok: the land from a base behind head refused rather than forking silently"
  else
    echo "FAIL: the land produced no change and said nothing actionable:"
    printf '%s\n' "$LAND" | sed 's/^/      /' | tail -3
    rc=1
  fi
  $M refresh mine >/dev/null 2>&1 || { echo "FAIL: refresh after the refusal failed"; rc=1; }
  if [ "$(cat ws/mine/a.txt 2>/dev/null)" != "A2" ]; then
    echo "FAIL: refresh lost the workspace's edit to a.txt"; rc=1
  fi
  LAND2=$($M land --agent mine --intent "change a only, after refresh" mine 2>&1)
  N2=$(printf '%s\n' "$LAND2" | grep -oE 'change [0-9]+ landed' | grep -oE '[0-9]+' | head -1)
  [ -n "$N2" ] || { printf '%s\n' "$LAND2" | tail -3; echo "FAIL: still cannot land after refresh"; rc=1; }
else
  echo "note: the land succeeded; then its own tree must already be correct"
fi

# The tree AT the landed change must not revert a file the workspace never touched.
if [ -n "$N2" ]; then
  $M workspace new at2 --base "$N2" >/dev/null 2>&1 || fail_setup "cannot check out change $N2"
  GOT=$(cat "ws/at2/b.txt" 2>/dev/null)
  if [ "$GOT" = "B2-newer" ]; then
    echo "ok: the tree at change $N2 keeps b.txt as lane one left it"
  else
    echo "FAIL: the tree at change $N2 has b.txt='$GOT', expected 'B2-newer'"
    echo "      a land from a base behind head published its base's copy of a file it never opened"
    rc=1
  fi
fi

# Main's head is NOT the bug: the auto-join merges both lanes correctly. Asserted so that a
# future fix cannot "pass" by breaking the join instead.
$M workspace new athead --base head >/dev/null 2>&1 || fail_setup "cannot check out head"
HA=$(cat ws/athead/a.txt 2>/dev/null); HB=$(cat ws/athead/b.txt 2>/dev/null)
if [ "$HA" = "A2" ] && [ "$HB" = "B2-newer" ]; then
  echo "ok: main's head still has both lanes (a=A2 b=B2-newer)"
else
  echo "FAIL: main's head lost a lane: a.txt='$HA' b.txt='$HB', expected A2 and B2-newer"
  rc=1
fi

[ $rc -eq 0 ] && echo "land_stale_base_tree: pass" || echo "land_stale_base_tree: FAIL"
exit $rc
