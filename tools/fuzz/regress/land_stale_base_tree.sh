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

# THE CONTRACT (the lead's decision, 2026-12-28): the landed change's tree is HEAD's tree plus
# this workspace's own edits. Untouched, unread paths come from head, never from the stale base.
#
# Deliberately NOT asserting a refusal, and deliberately NOT asserting a stale flag. An earlier
# draft of this test did both and was wrong on both counts:
#   - refusing whenever main moved would refuse most lands with this many agents, which is the
#     opposite of the goal; and
#   - `stale`/`conflicted` keep their existing meaning (read or write overlap). This lane neither
#     read nor wrote b.txt, so `flags: clean` is CORRECT here and the test says so below.
# The whole defect is the tree, so the tree is what is asserted.

[ -n "$N2" ] || { printf '%s\n' "$LAND" | tail -3
  echo "FAIL: the land did not succeed; the contract adds no new refusals"; exit 1; }

$M workspace new at2 --base "$N2" >/dev/null 2>&1 || fail_setup "cannot check out change $N2"
GOT_B=$(cat "ws/at2/b.txt" 2>/dev/null)
GOT_A=$(cat "ws/at2/a.txt" 2>/dev/null)

# 1. The untouched path comes from HEAD, not from the stale base. This is the defect.
if [ "$GOT_B" = "B2-newer" ]; then
  echo "ok: b.txt in change $N2 came from head"
else
  echo "REPRODUCED: b.txt in change $N2 is '$GOT_B', expected 'B2-newer' -- the landed change"
  echo "REPRODUCED: took its base's copy of a path the workspace never touched. The statement"
  echo "REPRODUCED: gate reads this tree, which is what turns a numbered head red (2189)."
  rc=1
fi

# 2. And the workspace's own edit is still in it.
if [ "$GOT_A" = "A2" ]; then
  echo "ok: a.txt in change $N2 is the workspace's own edit"
else
  echo "FAIL: a.txt in change $N2 is '$GOT_A', expected 'A2' -- the fix dropped the lane's edit"
  rc=1
fi

# 3. Flags keep their current meaning: no read or write overlap here, so clean is right.
if printf '%s\n' "$LAND" | grep -q 'flags: clean'; then
  echo "ok: flags clean, as the read/write-overlap meaning requires"
else
  echo "note: flags were not clean; that is only wrong if nothing read or wrote b.txt:"
  printf '%s\n' "$LAND" | grep -i flags | sed 's/^/      /'
fi

# 4. Main's head is NOT the bug -- the join already merges both lanes. Asserted so a fix cannot
#    "pass" by breaking the join instead.
$M workspace new athead --base head >/dev/null 2>&1 || fail_setup "cannot check out head"
HA=$(cat ws/athead/a.txt 2>/dev/null); HB=$(cat ws/athead/b.txt 2>/dev/null)
if [ "$HA" = "A2" ] && [ "$HB" = "B2-newer" ]; then
  echo "ok: main's head still has both lanes (a=A2 b=B2-newer)"
else
  echo "FAIL: main's head lost a lane: a.txt='$HA' b.txt='$HB', expected A2 and B2-newer"
  rc=1
fi

[ $rc -eq 0 ] && echo "land_stale_base_tree: pass" || echo "land_stale_base_tree: FAIL (expected until C31-R-stale-base-tree is fixed)"
exit $rc
