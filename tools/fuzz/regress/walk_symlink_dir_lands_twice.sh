#!/bin/sh
# Regression: a symlink to a DIRECTORY was followed by the walk, so everything under it
# landed twice -- once under the real directory and once under the link's name -- and the
# link itself was lost. Measured before the fix:
#
#   ws/w/real/one.txt, ws/w/mirror -> real
#   $ mochi land --agent x --intent "..." w     # change 2 landed, flags: clean
#   fresh checkout: /real /real/one.txt /mirror /mirror/one.txt   (.mochi/modes empty)
#
# So a workspace with a link to a directory silently doubled its contents on main, and the
# next checkout wrote two real directories where the workspace had one and a link. On a tree
# with a link to a large directory that is a copy of the whole subtree, and on a link that
# points at an ANCESTOR it is unbounded.
#
# Fixed by C27-R-modes-land's walk half: `symlinkMetadata` (an lstat) sees the link before
# `readDir` would descend, and it is recorded as its own target instead of entered.
#
# This fixture passes when the link lands as a link, its target's files land once, and the
# fresh checkout has the link back.
# Usage: tools/fuzz/regress/walk_symlink_dir_lands_twice.sh [MOCHI]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
[ -x "$M" ] || { echo "skip: no mochi (lake build mochi)"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$T" || exit 1
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p src && printf 'x\n' > src/a.txt
mkdir m && cd m || exit 1
$M init >/dev/null 2>&1 || fail "init"
$M snapshot --agent setup "$T/src" >/dev/null 2>&1 || fail "snapshot"
$M workspace new w --base head >/dev/null 2>&1 || fail "workspace new"
mkdir -p ws/w/real && printf 'one\n' > ws/w/real/one.txt
ln -s real ws/w/mirror

out=$($M land --agent x --intent "a symlink to a directory" w 2>&1) || fail "land: $out"
$M workspace new w2 --base head >/dev/null 2>&1 || fail "workspace new w2"
paths=$(find ws/w2 -name .mochi -prune -o -print | sed 's|^ws/w2||' | grep -v '^$' | sort | tr '\n' ' ')
echo "landed paths: $paths"
echo "  .mochi/modes = [$(tr '\n' ';' < ws/w2/.mochi/modes 2>/dev/null)]"

bad=0
case "$paths" in *"/mirror/one.txt"*) echo "  the link's target landed a second time under the link's name"; bad=1 ;; esac
[ -L ws/w2/mirror ] || { echo "  the link did not check out as a symlink"; bad=1; }
[ "$(readlink ws/w2/mirror 2>/dev/null)" = "real" ] ||
  { echo "  the link points at $(readlink ws/w2/mirror 2>/dev/null), not real"; bad=1; }
[ -f ws/w2/real/one.txt ] || { echo "  the real directory's file did not land"; bad=1; }
grep -q '^link mirror$' ws/w2/.mochi/modes 2>/dev/null ||
  { echo "  .mochi/modes does not name mirror as a link"; bad=1; }
case "$($M workspace status w2 2>&1 | head -1)" in
  *"no edits"*) ;;
  *) echo "  a fresh checkout is not identical to what landed: $($M workspace status w2 2>&1 | head -1)"; bad=1 ;;
esac
[ "$bad" = 0 ] || { echo "REPRODUCED: a symlink to a directory was followed by the walk"; exit 1; }
echo "ok: a symlink to a directory lands as a link, and its target's files land once"
