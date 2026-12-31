#!/bin/sh
# Genesis, a content edit, and a mode-only edit each preserve unrelated modes.
. "$(dirname "$0")/../checked_store.sh"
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
checked_store "$B/mochi" . "$T/src" || exit 2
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

# The fixture also supplies the checker project. Compare every input file separately.
for f in s.sh p.txt sub/n.txt sub/deep.sh; do cmp "$T/src/$f" "$W/$f"; done
printf 'edited\n' > "$W/p.txt"
"$B/mochi" land --agent t --intent "bytes only" w >/dev/null
[ "$("$B/mochi" log | wc -l)" -eq 2 ] || fail "a content edit added a mode change"
chmod -x "$W/s.sh"
"$B/mochi" land --agent t --intent "bit dropped" w >/dev/null
[ "$("$B/mochi" log | wc -l)" -eq 3 ] || fail "mode-only edit must add exactly one change"
"$B/mochi" workspace new w2 --base head >/dev/null
[ ! -x "$T/S/ws/w2/s.sh" ] || fail "s.sh kept its executable bit after the source dropped it"
[ -x "$T/S/ws/w2/sub/deep.sh" ] || fail "sub/deep.sh lost its bit when s.sh dropped one"

echo PASS
