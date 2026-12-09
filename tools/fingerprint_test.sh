#!/bin/sh
# The statement check from .olean files (docs/proof-plan-c17.md, "Statement
# fingerprints"): `leanfacts statements WS` against main's nodes, on a small
# Lake project built with the toolchain `spec/` builds with.
#   - nothing changed, and a proof-only change: nothing flagged
#   - a definition made weaker, the statement's text unchanged: the statement
#     that uses it is flagged, and only it (the elaborated type-hash gate
#     passes this landing; the fingerprint does not)
#   - a statement made weaker: flagged
#   - an approved statement: not reported
#   - a stale build, or none: exit 4, so the landing falls back to leanfacts
# Usage: tools/fingerprint_test.sh (after `lake build mochi leanfacts`; needs lake).
set -e
S=$(cd "$(dirname "$0")/../spec" && pwd); B=$S/.lake/build/bin; M=$B/mochi; LF=$B/leanfacts
export LEAN_SYSROOT=$(cd "$S" && lean --print-prefix); unset LEAN_PATH
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
hasnt() { printf '%s\n' "$1" | grep -q -- "$2" && fail "did not expect '$2' in: $1"; true; }
check() { set +e; out=$($LF . statements w 2>&1); rc=$?; set -e; }

mkdir -p src/W
printf 'name = "w"\ndefaultTargets = ["W"]\n\n[[lean_lib]]\nname = "W"\n' > src/lakefile.toml
cp "$S/lean-toolchain" src/
printf 'def IsGood (n : Nat) : Prop := 0 < n\n\ndef three : Nat := 3\n' > src/W/Defs.lean
printf 'import W.Defs\n\ntheorem good_one : IsGood 1 := by unfold IsGood; decide\n\ntheorem three_eq : three = 3 := rfl\n\ntheorem two : 2 = 2 := rfl\n' > src/W/Thms.lean
printf 'import W.Thms\n' > src/W.lean
$M init >/dev/null; $M snapshot --agent setup src >/dev/null
$M workspace new mainb --base head >/dev/null; $M workspace new w --base head >/dev/null
printf 'pin good_one\npin three_eq\npin two\n' > .mochi/pinned
(cd ws/mainb && lake build >/dev/null 2>&1) || fail "lake build main"
$LF . write >/dev/null 2>&1 || fail "leanfacts write (the base file)"
$LF . nodes-main ws/mainb >/dev/null 2>&1 || fail "nodes-main"

# no build in the workspace yet: cannot say
check; [ "$rc" = 4 ] || fail "no build: exit $rc, expected 4: $out"; has "$out" '"fallback"'
(cd ws/w && lake build >/dev/null 2>&1)
check; [ "$rc" = 0 ] || fail "no change: exit $rc: $out"; has "$out" '"pinned_changed":\[\]'

# a proof-only change
printf 'import W.Defs\n\ntheorem good_one : IsGood 1 := by simp [IsGood]\n\ntheorem three_eq : three = 3 := rfl\n\ntheorem two : 2 = 2 := rfl\n' > ws/w/W/Thms.lean
check; [ "$rc" = 4 ] || fail "stale build: exit $rc, expected 4: $out"
(cd ws/w && lake build >/dev/null 2>&1)
check; [ "$rc" = 0 ] || fail "proof-only: exit $rc: $out"; has "$out" '"pinned_changed":\[\]'

# a weaker definition, the statement's text unchanged
printf 'def IsGood (n : Nat) : Prop := True\n\ndef three : Nat := 3\n' > ws/w/W/Defs.lean
(cd ws/w && lake build >/dev/null 2>&1) || fail "lake build (weaker definition)"
check; [ "$rc" = 3 ] || fail "weaker definition: exit $rc: $out"
has "$out" '"pinned_changed":\["good_one"\]'; hasnt "$out" 'three_eq'; hasnt "$out" '"two"'
# approved: not reported
printf 'pin good_one\npin three_eq\npin two\napprove good_one\n' > .mochi/pinned
check; [ "$rc" = 0 ] || fail "approved: exit $rc: $out"
printf 'pin good_one\npin three_eq\npin two\n' > .mochi/pinned

# a weaker statement
printf 'def IsGood (n : Nat) : Prop := 0 < n\n\ndef three : Nat := 3\n' > ws/w/W/Defs.lean
printf 'import W.Defs\n\ntheorem good_one : IsGood 1 := by unfold IsGood; decide\n\ntheorem three_eq : three = 3 := rfl\n\ntheorem two : True := trivial\n' > ws/w/W/Thms.lean
(cd ws/w && lake build >/dev/null 2>&1) || fail "lake build (weaker statement)"
check; [ "$rc" = 3 ] || fail "weaker statement: exit $rc: $out"
has "$out" '"pinned_changed":\["two"\]'

echo "fingerprint statement check: ok"
