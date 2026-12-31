#!/bin/sh
# Compare real Lean modules through the only public writer. Failed checks leave
# the numbered root and the two WAL files unchanged. Tests run in a private store.
set -eu
TOOLS=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
S=$TOOLS/../spec
B=$S/.lake/build/bin
M=$B/mochi
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cd "$T"
mkdir -p src/spec/Mochi
cp "$S/lean-toolchain" src/spec
sed 's/"mochi"/"fixture"/' "$S/lake-manifest.json" > src/spec/lake-manifest.json
printf 'import Lake\nopen Lake DSL\npackage fixture\nlean_lib Mochi\n' > src/spec/lakefile.lean
printf 'import Mochi.Thms\n' > src/spec/Mochi.lean
printf 'def IsGood (n : Nat) : Prop := 0 < n\ndef three : Nat := 3\n' > src/spec/Mochi/Defs.lean
printf 'import Mochi.Defs\ntheorem good_one : IsGood 1 := by unfold IsGood; decide\ntheorem three_eq : three = 3 := rfl\ntheorem two : 2 = 2 := rfl\n' > src/spec/Mochi/Thms.lean
: > src/spec/pinned
python3 "$TOOLS/fuzz/checked_genesis.py" --mochi "$M" --mochid "$B/mochid" \
    --source "$T/src" --store "$T/store" --env "$T/env"
. "$T/env"
cd store
refused() {
    cp .mochi/log "$T/log"
    cp .mochi/objects "$T/objects"
    if "$M" land --agent fixture --intent "$1" w >"$T/out" 2>&1; then
        echo "accepted $1" >&2
        exit 1
    fi
    cmp .mochi/log "$T/log"
    cmp .mochi/objects "$T/objects"
    key=$(awk '/^private proposal P-/{print $3}' "$T/out")
    "$M" proposal file "$key" "spec/Mochi/$2.lean" | cmp - "ws/w/spec/Mochi/$2.lean"
}
"$M" workspace new w --base head
lib=ws/w/spec/Mochi
sed 's/unfold IsGood; decide/simp [IsGood]/' ../src/spec/Mochi/Thms.lean > "$lib/Thms.lean"
"$M" land --agent fixture --intent proof w
sed 's/0 < n/True/' ../src/spec/Mochi/Defs.lean > "$lib/Defs.lean"
refused meaning Defs
cp ../src/spec/Mochi/Defs.lean "$lib/Defs.lean"
sed 's/2 = 2 := rfl/True := trivial/' ../src/spec/Mochi/Thms.lean > "$lib/Thms.lean"
refused statement Thms
printf 'approve two\n' > ws/w/spec/pinned
refused self-approval Thms
: > ws/w/spec/pinned
cp ../src/spec/Mochi/Thms.lean "$lib/Thms.lean"
printf '\ntheorem additional : True := trivial\n' >> "$lib/Thms.lean"
"$M" land --agent fixture --intent restored w
echo notes > ws/w/notes
"$M" land --agent fixture --intent notes w
"$M" log --json | python3 -c 'import json,sys
rows = json.load(sys.stdin)["changes"]
assert [(r["id"], r["deps"]) for r in rows] == [(1, []), (2, [1]), (3, [2]), (4, [3])], rows'
echo 'checked publication fingerprints passed'
