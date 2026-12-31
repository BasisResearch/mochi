#!/bin/sh
# C27-R-modes end to end: the executable bit and symlinks survive git -> Mochi -> git, and a
# Mochi checkout puts them on disk.
#
# The gap this closes (C27-R-modes-design, measured on Cove): Mochi recorded content and
# nothing else, so 68 executable scripts checked out non-executable and `terminfo/78`, a
# symlink, checked out as a one-byte plain file holding its target. The mirror's keepmodes
# could only put a mode back BY PATH from the GitHub parent, so Mochi could never ask for a
# bit to be dropped, and a new path was always 100644.
#
# Four things are checked:
#   1. `mogi import` reads git's mode: 100755 becomes an `exe` inode, 120000 a `link`
#   2. `mogi export` writes them back, so `git ls-tree` of the exported tree has 100755/120000
#   3. a plain file stays 100644, and a mode can be DROPPED (chmod -x through a checked landing,
#      exported). An import only fills a fresh store: a second one is refused and writes nothing
#   4. `mochi workspace new` sets the bit and creates the symlink on disk
# Usage: tools/modes_mirror_test.sh
. "$(dirname "$0")/fuzz/checked_store.sh"
set -u
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
MOGI=$B/mogi; MOCHI=$B/mochi
[ -x "$MOGI" ] && [ -x "$MOCHI" ] || { echo "modes mirror: skipped (no binaries; lake build mogi mochi)"; exit 0; }
command -v git >/dev/null || { echo "modes mirror: skipped (no git)"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
cd "$T" || exit 1

# a git repository with an executable, a symlink and a plain file
git init -q g && cd g
git config user.email t@t; git config user.name t
printf '#!/bin/sh\necho hi\n' > run.sh; chmod +x run.sh
printf 'plain\n' > p.txt
ln -s p.txt link
git add -A; git commit -qm one
cd "$T"

# 1. import into a fresh Mochi store
mkdir m && (cd m && $MOGI import --mochi "$T/g" >/dev/null 2>&1) || fail "mogi import"
[ -d m/.mochi ] || fail "no store after import"

# 4. a checkout puts the bit and the link on disk
(cd m && $MOCHI workspace new w --base head >/dev/null 2>&1) || fail "workspace new"
[ -x m/ws/w/run.sh ] || fail "run.sh is not executable in the checkout"
[ -L m/ws/w/link ] || fail "link is not a symlink in the checkout"
[ "$(readlink m/ws/w/link)" = "p.txt" ] || fail "link points at $(readlink m/ws/w/link), not p.txt"
[ -f m/ws/w/p.txt ] && [ ! -x m/ws/w/p.txt ] || fail "p.txt should be a plain, non-executable file"
grep -q '^exe run.sh$' m/ws/w/.mochi/modes || fail ".mochi/modes does not name run.sh"
grep -q '^link link$' m/ws/w/.mochi/modes || fail ".mochi/modes does not name link"

# 2. export back to a new git repository and read the modes git has
git init -q out
(cd m && $MOGI export "$T/out" --branch mochi >/dev/null 2>&1) || fail "mogi export"
tree=$(git -C out rev-parse refs/heads/mochi 2>/dev/null) || fail "no exported branch"
mode() { git -C out ls-tree -r "$tree" -- "$1" | cut -d' ' -f1; }
[ "$(mode run.sh)" = 100755 ] || fail "export: run.sh is $(mode run.sh), not 100755"
[ "$(mode link)" = 120000 ] || fail "export: link is $(mode link), not 120000"
[ "$(mode p.txt)" = 100644 ] || fail "export: p.txt is $(mode p.txt), not 100644"

# a second import cannot add to the store: checked landing is the only writer after the first
(cd g && chmod -x run.sh && git add -A && git commit -qm two >/dev/null 2>&1) || fail "git commit two"
before=$(cksum m/.mochi/objects m/.mochi/log)
(cd m && $MOGI import --mochi "$T/g" >/dev/null 2>&1) && fail "an import into an existing store was accepted"
[ "$before" = "$(cksum m/.mochi/objects m/.mochi/log)" ] || fail "a refused import wrote to the store"

# 3. a mode can be DROPPED, which keepmodes cannot do: chmod -x, landed, and both the next
#    checkout and the next export agree
mkdir src c; printf '#!/bin/sh\necho hi\n' > src/run.sh; chmod +x src/run.sh
printf 'plain\n' > src/p.txt; ln -s p.txt src/link
checked_store "$MOCHI" c src || fail "checked store"
(cd c && $MOCHI workspace new w --base head >/dev/null 2>&1) || fail "workspace new w"
[ -x c/ws/w/run.sh ] || fail "run.sh is not executable before the drop"
chmod -x c/ws/w/run.sh
(cd c && $MOCHI land w >/dev/null) || fail "land the drop"
(cd c && $MOCHI workspace new w2 --base head >/dev/null 2>&1) || fail "workspace new w2"
[ -x c/ws/w2/run.sh ] && fail "run.sh kept its exec bit after it was dropped"
grep -q '^exe run.sh$' c/ws/w2/.mochi/modes && fail ".mochi/modes still names run.sh as exe"
[ -L c/ws/w2/link ] || fail "link stopped being a symlink after the drop"
git init -q out2
(cd c && $MOGI export "$T/out2" --branch mochi >/dev/null 2>&1) || fail "mogi export after the drop"
tree2=$(git -C out2 rev-parse refs/heads/mochi) || fail "no exported branch after the drop"
mode2() { git -C out2 ls-tree -r "$tree2" -- "$1" | cut -d' ' -f1; }
[ "$(mode2 run.sh)" = 100644 ] || fail "export after the drop: run.sh is $(mode2 run.sh), not 100644"
[ "$(mode2 link)" = 120000 ] || fail "export after the drop: link lost its symlink mode"

echo "modes mirror: ok"
