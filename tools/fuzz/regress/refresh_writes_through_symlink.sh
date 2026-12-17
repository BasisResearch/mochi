#!/bin/sh
# Regression: a write went THROUGH a stale symlink, destroying a file the command never
# meant to touch. The shell's `perform` wrote a workspace file by path, and if the path was
# a symlink on disk the bytes went into the file it POINTED AT.
#
# Measured on head 1705, where a symlink's target is repointed on main:
#   q holds link -> a.txt (as landed);  main repoints it to b.txt
#   q refreshes:  q/a.txt now contains "b.txt"   <-- A's file, overwritten
#                 q/link -> b.txt                <-- looks right, because applyModes rebuilt
#                                                    the link FROM the corrupted file
# So a refresh silently lost the bytes of a file main did not change, which is the C3 class,
# and the reply said nothing. It needs no conflict and no mode change of the agent's own.
#
# Fixed with the drop half of applyModes (C27-R-refresh-cannot-drop-modes): `perform` removes
# a symlink at a path it is about to write, so the write creates a regular file instead of
# following the link.
#
# Usage: tools/fuzz/regress/refresh_writes_through_symlink.sh [MOCHI]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
[ -x "$M" ] || { echo "skip: no mochi (lake build mochi)"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$T" || exit 1
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p src && printf 'A\n' > src/a.txt && printf 'B\n' > src/b.txt
mkdir m && cd m || exit 1
$M init >/dev/null 2>&1 || fail init
$M snapshot --agent setup "$T/src" >/dev/null 2>&1 || fail snapshot

$M workspace new p --base head >/dev/null 2>&1 || fail "ws p"
ln -s a.txt ws/p/link
$M land --agent x --intent "a symlink" p >/dev/null 2>&1 || fail "land the link"
$M workspace new q --base head >/dev/null 2>&1 || fail "ws q"
[ -L ws/q/link ] || fail "the fixture is vacuous: q's checkout is not a symlink"

# main repoints the link; q refreshes onto it
$M workspace new r --base head >/dev/null 2>&1 || fail "ws r"
rm ws/r/link && ln -s b.txt ws/r/link
$M land --agent x --intent "repoint the link" r >/dev/null 2>&1 || fail "land the repoint"
$M refresh q >/dev/null 2>&1 || fail "refresh q"

bad=0
[ "$(cat ws/q/a.txt)" = "A" ] || { echo "  q/a.txt is \"$(cat ws/q/a.txt)\", not A: the write went through the link"; bad=1; }
[ "$(cat ws/q/b.txt)" = "B" ] || { echo "  q/b.txt is \"$(cat ws/q/b.txt)\", not B"; bad=1; }
[ -L ws/q/link ] || { echo "  q/link is no longer a symlink"; bad=1; }
[ "$(readlink ws/q/link 2>/dev/null)" = "b.txt" ] ||
  { echo "  q/link points at $(readlink ws/q/link 2>/dev/null), not b.txt"; bad=1; }
case "$($M workspace status q 2>&1 | head -1)" in
  *"no edits"*) ;;
  *) echo "  q is not identical to its new base: $($M workspace status q 2>&1 | head -1)"; bad=1 ;;
esac
[ "$bad" = 0 ] || { echo "REPRODUCED: a refresh wrote through a stale symlink"; exit 1; }
echo "ok: a write replaces a stale symlink instead of following it"
