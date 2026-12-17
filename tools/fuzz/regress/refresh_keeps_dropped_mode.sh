#!/bin/sh
# Regression: a refresh could only ADD a mode. `applyModes` ran `chmod +x` for every `exe`
# line and made a symlink for every `link` line, and nothing removed a mode the new base no
# longer gives, so a workspace checked out before a mode was dropped on main kept the bit on
# disk for ever -- and its next landing REPORTED the file as executable, so the land-side mode
# op put the bit back on main. Measured on 1702 (C27-R-refresh-drops-modes's own damage): a
# workspace checked out at 1688, when main gave five files the exec bit, still had all five on
# disk after refreshing to 1702, when main gave none of them a bit; its own .mochi/modes
# correctly named none of them, so the files and the record disagreed.
#
# Two consequences, both checked here:
#   1. a refresh leaves the disk disagreeing with the base it moved to
#   2. the next landing from that workspace RE-ADDS the bit, silently reverting the drop --
#      the C27-R-refresh-drops-modes shape with the sign flipped
#
# Usage: tools/fuzz/regress/refresh_keeps_dropped_mode.sh [MOCHI]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
[ -x "$M" ] || { echo "skip: no mochi (lake build mochi)"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$T" || exit 1
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p src && printf 'echo hi\n' > src/run.sh && printf 'x\n' > src/a.txt
mkdir m && cd m || exit 1
$M init >/dev/null 2>&1 || fail init
$M snapshot --agent setup "$T/src" >/dev/null 2>&1 || fail snapshot

# A gives run.sh the bit; B checks out while it has it
$M workspace new a --base head >/dev/null 2>&1 || fail "ws a"
chmod +x ws/a/run.sh
$M land --agent a --intent "chmod +x" a >/dev/null 2>&1 || fail "land +x"
$M workspace new b --base head >/dev/null 2>&1 || fail "ws b"
[ -x ws/b/run.sh ] || fail "the fixture is vacuous: B's checkout did not get the bit"

# A drops it again
$M workspace new c --base head >/dev/null 2>&1 || fail "ws c"
chmod -x ws/c/run.sh
$M land --agent a --intent "chmod -x" c >/dev/null 2>&1 || fail "land -x"
$M workspace new d --base head >/dev/null 2>&1 || fail "ws d"
[ -x ws/d/run.sh ] && fail "the fixture is vacuous: the drop did not land"

# B refreshes onto the drop: its disk must stop disagreeing with its base
$M refresh b >/dev/null 2>&1 || fail "refresh b"
bad=0
grep -q '^exe run.sh$' ws/b/.mochi/modes 2>/dev/null &&
  { echo "  B's modes file still names run.sh after the drop"; bad=1; }
[ -x ws/b/run.sh ] && { echo "  B's run.sh is still executable after refreshing onto the drop"; bad=1; }

# and B's next landing must not put the bit back
printf 'y\n' > ws/b/a.txt
$M land --agent b --intent "an unrelated byte edit" b >/dev/null 2>&1 || fail "land from b"
$M workspace new e --base head >/dev/null 2>&1 || fail "ws e"
[ -x ws/e/run.sh ] && { echo "  B's landing re-added the bit: A's chmod -x was reverted"; bad=1; }
[ "$bad" = 0 ] || { echo "REPRODUCED: a refresh cannot drop a mode, and the next landing re-adds it"; exit 1; }
echo "ok: a refresh drops a mode the new base no longer gives, and the next landing keeps it dropped"
