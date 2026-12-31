#!/bin/sh
# Regression: `workspace new W --base head --from C` must not undo what landed since C's base.
# In a file both C and main edited, on different lines, C's copy still has the old bytes of
# main's line. Copied whole over main's file, those old bytes read as W's own edit: W starts at
# head, so its landing is not stale, and it puts them back over another agent's landed edit with
# `flags: clean`. A file only main edited is checked too.
# Either W carries C's edit and keeps main's, or a command refuses.
# Usage: tools/fuzz/regress/from_keeps_main_edit.sh [MOCHI] [MOCHID]
. "$(dirname "$0")/../checked_store.sh"
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin; M=${1:-$B/mochi}
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
unset MOCHI_REMOTE
setup() { echo "setup: $1"; exit 2; }
cd "$T" || exit 2
mkdir src S; printf 'old\n' > src/theirs.txt; printf '1\n2\n3\n4\n5\n6\n7\n' > src/both.txt
echo delete > src/drop.txt
checked_store "$M" S src || setup genesis
cd S || exit 2
for w in other c; do "$M" workspace new $w --base head >/dev/null || setup "workspace $w"; done
printf 'landed by other\n' > ws/other/theirs.txt
printf '1 landed by other\n2\n3\n4\n5\n6\n7\n' > ws/other/both.txt
"$M" land other >/dev/null || setup "the other agent's landing"
printf '1\n2\n3\n4\n5\n6\n7 edited by c\n' > ws/c/both.txt
printf 'new\n' > ws/c/carried.txt
chmod +x ws/c/carried.txt
ln -s carried.txt ws/c/ref
rm ws/c/drop.txt
cp .mochi/log "$T/pre.log"
cp .mochi/objects "$T/pre.objects"
new=0; "$M" workspace new fresh --base head --from c > "$T/new.out" 2>&1 || new=$?
land=0; [ $new != 0 ] || "$M" land fresh > "$T/land.out" 2>&1 || land=$?
"$M" show both.txt > "$T/both"; "$M" show theirs.txt > "$T/theirs"
if ! grep -qx '1 landed by other' "$T/both" || ! grep -qx 'landed by other' "$T/theirs"; then
  echo "REPRODUCED: landing a workspace made with --from undid another agent's landed edit (exit $land):"
  sed 's/^/  /' "$T/land.out"
  exit 1
fi
[ $new != 0 ] || [ $land != 0 ] || grep -qx '7 edited by c' "$T/both" ||
  { echo "REPRODUCED: --from lost the edit it was asked to carry"; exit 1; }
grep -qx '7 edited by c' ws/c/both.txt || { echo "REPRODUCED: the source workspace lost its edit"; exit 1; }
[ "$new" = 1 ] && grep -q 'both workspaces changed both.txt' "$T/new.out" ||
  { cat "$T/new.out"; echo "expected a specific overlap refusal"; exit 1; }
cmp .mochi/log "$T/pre.log" && cmp .mochi/objects "$T/pre.objects" || exit 1
[ ! -e ws/fresh/carried.txt ] && [ -f ws/fresh/drop.txt ] || exit 1
cmp ws/fresh/both.txt ws/other/both.txt || exit 1
# An identical edit is harmless. Carry unrelated additions, modes, links and deletion.
cp ws/other/both.txt ws/c/both.txt
"$M" workspace new good --base head --from c || exit 1
cmp ws/good/theirs.txt ws/other/theirs.txt && cmp ws/good/both.txt ws/other/both.txt || exit 1
[ -x ws/good/carried.txt ] && [ "$(readlink ws/good/ref)" = carried.txt ] &&
  [ ! -e ws/good/drop.txt ] && cmp ws/good/carried.txt ws/c/carried.txt || exit 1
cmp .mochi/log "$T/pre.log" && cmp .mochi/objects "$T/pre.objects" || exit 1
echo "ok: --from refuses overlap and carries disjoint edits without rewriting main"
