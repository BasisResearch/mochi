#!/bin/sh
# `mochi snapshot DIR` must record the directory's modes (C27-R-snapshot-drops-exe-bit).
#
# Snapshot was the last writer in this area that recorded no kinds at all: `mogi import`
# reads git's 100755 and 120000 into Tree.Kind (1591), a landing emits mode ops through
# modeStep (1656), refresh rewrites the workspace's modes file (1695) and drops bits as
# well as setting them (1706), and `mogi export` writes modeOfKind. A store bootstrapped
# with `mochi snapshot DIR` started modeless, so its checkout disagreed with the very
# directory it was taken from -- an executable came back 0644 and a symlink came back as
# a regular file holding its target's name.
#
# Checked here, in BOTH directions, against the source tree it was taken from:
#   1. the executable is executable in the checkout, and the plain file is not
#   2. the symlink is a symlink, and its TARGET reads back
#   3. .mochi/modes names exactly the non-plain paths
#   4. nothing else gained a bit: every other path is plain in the checkout
#   5. a second snapshot of the same tree lands no further mode change (idempotent)
#   6. dropping the bit in the source and snapshotting again drops it in the checkout
# Usage: tools/fuzz/regress/snapshot_keeps_modes.sh   (after `lake build mochi`)
set -eu
R=$(cd "$(dirname "$0")/../../.." && pwd); B=$R/spec/.lake/build/bin
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
# A scratch store in a temp dir, as wsrm_discards_unlanded.sh does: the floor guards real
# stores on a full disk, not a fixture that makes three changes.
export MOCHI_DISK_FLOOR=0

mkdir -p "$T/src/sub"
printf '#!/bin/sh\necho hi\n' > "$T/src/s.sh"; chmod +x "$T/src/s.sh"
printf 'plain\n' > "$T/src/p.txt"
printf 'nested\n' > "$T/src/sub/n.txt"
printf '#!/bin/sh\necho deep\n' > "$T/src/sub/deep.sh"; chmod +x "$T/src/sub/deep.sh"
( cd "$T/src" && ln -s p.txt link.txt )

mkdir "$T/S"; cd "$T/S"
"$B/mochi" init >/dev/null
"$B/mochi" snapshot --agent t --intent "the source tree" "$T/src" >/dev/null
"$B/mochi" workspace new w --base head >/dev/null
W=$T/S/ws/w

# 1. executables
[ -x "$W/s.sh" ] || fail "s.sh is not executable in the checkout"
[ -x "$W/sub/deep.sh" ] || fail "sub/deep.sh is not executable in the checkout"
[ ! -x "$W/p.txt" ] || fail "p.txt gained an executable bit"
[ ! -x "$W/sub/n.txt" ] || fail "sub/n.txt gained an executable bit"

# 2. the symlink and its target
[ -L "$W/link.txt" ] || fail "link.txt is not a symlink in the checkout"
[ "$(readlink "$W/link.txt")" = "p.txt" ] || fail "link.txt points at $(readlink "$W/link.txt"), not p.txt"
[ "$(cat "$W/link.txt")" = "plain" ] || fail "link.txt does not read through to p.txt"

# 3. the modes file names exactly the non-plain paths
sort < "$W/.mochi/modes" > "$T/got.modes"
printf 'exe s.sh\nexe sub/deep.sh\nlink link.txt\n' | sort > "$T/want.modes"
diff "$T/want.modes" "$T/got.modes" > /dev/null ||
  fail "the modes file is not the three non-plain paths: $(tr '\n' ' ' < "$T/got.modes")"

# 4. the bytes are still the source's bytes
diff -r --no-dereference "$T/src" "$W" > "$T/d.out" 2>&1 || true
grep -v '^Only in .*: \.mochi$' "$T/d.out" > "$T/d.real" || true
[ ! -s "$T/d.real" ] || fail "the checkout differs from the source: $(head -2 "$T/d.real")"

# 5. a second snapshot of the same tree adds no mode change
before=$("$B/mochi" log | wc -l)
"$B/mochi" snapshot --agent t --intent "again" "$T/src" >/dev/null
after=$("$B/mochi" log | wc -l)
[ "$((after - before))" -le 1 ] ||
  fail "a second snapshot of an unchanged tree added $((after - before)) changes, not one"

# 6. dropping the bit at the source drops it in a fresh checkout
chmod -x "$T/src/s.sh"
"$B/mochi" snapshot --agent t --intent "bit dropped" "$T/src" >/dev/null
"$B/mochi" workspace new w2 --base head >/dev/null
[ ! -x "$T/S/ws/w2/s.sh" ] || fail "s.sh kept its executable bit after the source dropped it"
[ -x "$T/S/ws/w2/sub/deep.sh" ] || fail "sub/deep.sh lost its bit when s.sh dropped one"

echo PASS
