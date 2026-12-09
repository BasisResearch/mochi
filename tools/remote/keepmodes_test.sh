#!/bin/sh
# The GitHub mirror keeps modes Mochi does not record (mochi-github-sync, keepmodes): an
# exported tree (every file 100644) gets back the parent's mode for each path whose blob is
# unchanged, so executables and symlinks survive and an unchanged tree exports to exactly
# the parent's tree; a changed or new file is 100644, and a 100644 file stays 100644.
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
cd "$T"; git init -q r; cd r
git config user.email t@t; git config user.name t
printf 'run\n' > x.sh; chmod +x x.sh; printf 'edit\n' > y.sh; chmod +x y.sh; printf 'plain\n' > p.txt
ln -s p.txt link; mkdir d; printf 'deep\n' > d/z.sh; chmod +x d/z.sh
git add -A; git commit -qm parent; P=$(git rev-parse HEAD)
# what mogi export makes: the same contents, every mode 100644, y.sh edited, n.sh new
rm link; printf 'p.txt' > link; chmod -x x.sh d/z.sh; printf 'edited\n' > y.sh; chmod -x y.sh; printf 'new\n' > n.sh
git add -A; E=$(git write-tree); git checkout -q -- . 2>/dev/null || true
km() { KEEPMODES_ONLY=1 sh "$R/tools/site/mochid/mochi-github-sync" "$PWD" "$1" "$2"; }
t=$(km $E $P)
mode() { git ls-tree -r $t -- "$1" | cut -d' ' -f1; }
[ "$(mode x.sh)" = 100755 ] || fail "x.sh lost its exec bit"
[ "$(mode d/z.sh)" = 100755 ] || fail "d/z.sh lost its exec bit"
[ "$(mode link)" = 120000 ] || fail "link is no longer a symlink"
[ "$(mode y.sh)" = 100644 ] || fail "edited y.sh: $(mode y.sh)"
[ "$(mode n.sh)" = 100644 ] || fail "new n.sh: $(mode n.sh)"
[ "$(mode p.txt)" = 100644 ] || fail "p.txt"
# an unchanged export is exactly the parent's tree (build it from the parent's entries, every mode 100644)
U=$(git ls-tree -r $P | while read -r m ty h p; do
  if [ $m = 120000 ]; then printf '100644 blob %s\t%s\n' $h "$p"; else printf '100644 %s %s\t%s\n' $ty $h "$p"; fi
done | GIT_INDEX_FILE=$T/u.index git update-index --index-info && GIT_INDEX_FILE=$T/u.index git write-tree)
[ "$(km $U $P)" = "$(git rev-parse $P^{tree})" ] || fail "an unchanged export is not the parent's tree"
# nothing to restore: the tree comes back as is
[ "$(km $(git rev-parse $P^{tree}) $P)" = "$(git rev-parse $P^{tree})" ] || fail "identity"
echo PASS
