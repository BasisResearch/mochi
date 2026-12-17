#!/bin/sh
# Regression: a DANGLING symlink in a workspace aborted the command. The shell's walk read
# every entry through `metadata`, which is a stat, so a link whose target does not exist
# failed before anything was planned:
#
#   $ ln -s nowhere.txt ws/w/dangling
#   $ mochi land --agent x --intent "..." w
#   uncaught exception: no such file or directory (error code: 2)
#     file: ws/w/dangling
#
# Nothing landed, and no message said which file or why. Cove has a symlink, so this is on
# the path that matters: one dangling link anywhere under a workspace stopped land, refresh
# and status for that workspace until a person found and deleted it.
#
# Fixed by C27-R-modes-land's walk half: `symlinkMetadata` (an lstat) sees a link as a link
# before anything opens it, and the link is recorded as its own target (`readlink`), which is
# what git's 120000 blob, `mogi import` and the checkout already agree on.
#
# This fixture passes when the landing goes through and the dangling link checks out as a
# symlink on the same target.
# Usage: tools/fuzz/regress/walk_dangling_symlink_aborts.sh [MOCHI]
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
ln -s nowhere.txt ws/w/dangling

out=$($M land --agent x --intent "a dangling symlink" w 2>&1)
rc=$?
echo "land exit=$rc: $(printf '%s' "$out" | head -3 | tr '\n' ' ')"
case "$out" in
  *"uncaught exception"*) echo "REPRODUCED: a dangling symlink aborted the walk; nothing landed"; exit 1 ;;
esac
[ "$rc" = 0 ] || { echo "REPRODUCED: the landing did not go through"; exit 1; }

$M workspace new w2 --base head >/dev/null 2>&1 || fail "workspace new w2"
bad=0
[ -L ws/w2/dangling ] || { echo "  the dangling link did not check out as a symlink"; bad=1; }
[ "$(readlink ws/w2/dangling 2>/dev/null)" = "nowhere.txt" ] ||
  { echo "  the link points at $(readlink ws/w2/dangling 2>/dev/null), not nowhere.txt"; bad=1; }
grep -q '^link dangling$' ws/w2/.mochi/modes 2>/dev/null ||
  { echo "  .mochi/modes does not name dangling as a link"; bad=1; }
# the round trip: the checkout reads back as exactly what was landed
case "$($M workspace status w2 2>&1 | head -1)" in
  *"no edits"*) ;;
  *) echo "  a fresh checkout of the landed link is not identical to it: $($M workspace status w2 2>&1 | head -1)"; bad=1 ;;
esac
[ "$bad" = 0 ] || { echo "REPRODUCED: the dangling link did not survive the landing"; exit 1; }
echo "ok: a dangling symlink lands as a link with its target, and the command goes through"
