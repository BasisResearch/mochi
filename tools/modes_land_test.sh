#!/bin/sh
# C27-R-modes-land end to end: a workspace file whose exec bit differs from the base lands as
# a mode op, and a rename carries the bit onto its new key.
#
# The gap this closes (C27-R-land-drops-modes, measured by fuzz on 1613): `chmod +x` in a
# workspace landed with a clean reply and no mode change, so the bit was lost at the next
# checkout; and editing an executable's bytes kept its bit, but a RENAME did not -- the new
# key at the destination carried no mode, so a script silently became a plain 644 file.
#
# Five things are checked:
#   1. `chmod +x` in a workspace lands, and the next checkout is executable
#   2. a rename carries the bit onto the new key (fuzz's fixture)
#   3. `chmod -x` lands as a drop
#   4. a plain file never becomes executable
#   5. the mode-free half: a bytes-only landing adds its own change and no mode change
# Usage: tools/modes_land_test.sh [MOCHI]
set -u
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
MOCHI=${1:-$B/mochi}
[ -x "$MOCHI" ] || { echo "modes land: skipped (no binary; lake build mochi)"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
cd "$T" || exit 1

mkdir src && printf 'echo hi\n' > src/run.sh && printf 'x\n' > src/plain.txt
mkdir m && cd m || exit 1
$MOCHI init >/dev/null 2>&1 || fail "init"
$MOCHI snapshot --intent "first" "$T/src" >/dev/null 2>&1 || fail "snapshot"

# 1. chmod +x in a workspace lands
$MOCHI workspace new w1 --base head >/dev/null 2>&1 || fail "workspace new w1"
[ -x ws/w1/run.sh ] && fail "run.sh is executable before anything set the bit"
chmod +x ws/w1/run.sh
out=$($MOCHI land --intent "exec bit" w1 2>&1) || fail "land +x: $out"
$MOCHI workspace new w2 --base head >/dev/null 2>&1 || fail "workspace new w2"
[ -x ws/w2/run.sh ] || fail "the exec bit did not land: the checkout is not executable"
# 4. a plain file is untouched
[ -x ws/w2/plain.txt ] && fail "a plain file came back executable"

# 2. a rename carries the bit (fuzz's fixture on 1613)
mv ws/w2/run.sh ws/w2/moved.sh
out=$($MOCHI land --intent "rename an executable" w2 2>&1) || fail "land rename: $out"
$MOCHI workspace new w3 --base head >/dev/null 2>&1 || fail "workspace new w3"
[ -f ws/w3/moved.sh ] || fail "the rename did not land"
[ -x ws/w3/moved.sh ] || fail "a rename lost the exec bit (C27-R-land-drops-modes, second half)"

# 3. chmod -x lands as a drop
chmod -x ws/w3/moved.sh
out=$($MOCHI land --intent "drop the bit" w3 2>&1) || fail "land -x: $out"
$MOCHI workspace new w4 --base head >/dev/null 2>&1 || fail "workspace new w4"
[ -x ws/w4/moved.sh ] && fail "chmod -x did not land: the checkout is still executable"

# 5. the mode-free half: a bytes-only landing lands one change, not two
before=$($MOCHI log | grep -c . )
printf 'y\n' > ws/w4/plain.txt
out=$($MOCHI land --intent "bytes only" w4 2>&1) || fail "land bytes: $out"
last=$($MOCHI log -n 1 | head -1)
case "$last" in *"file modes"*) fail "a bytes-only landing added a mode change: $last";; esac

echo "modes land: ok"
