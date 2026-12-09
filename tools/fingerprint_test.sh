#!/bin/sh
# The statement check from .olean files (docs/proof-plan-c17.md, "Statement
# fingerprints"), on a small Lake project built with spec/'s toolchain:
#   - `leanfacts statements WS BUILT` against main's nodes: nothing changed and
#     a proof-only change flag nothing; a definition made weaker with the
#     statement's text unchanged flags exactly the statement using it; an
#     approved statement is not reported; no build, a stale build, or a build
#     of other sources exits 4
#   - the build that counts is the harness's (BUILT), never the workspace's own
#   - `mochi land` with MOCHI_LEANFACTS runs it: the gate flags the weaker
#     definition, and falls back to `leanfacts write-all` when the fingerprints
#     cannot say (main moved and its nodes were not promoted)
#   - `promote` after a clean landing keeps the fast path, and so does a landing
#     that touches no Lean file
#   - `factscheck olean`: the facts read off the .olean files are the
#     elaborator's (P1-P3)
# Usage: tools/fingerprint_test.sh (after `lake build mochi leanfacts factscheck`; needs lake).
set -e
S=$(cd "$(dirname "$0")/../spec" && pwd); B=$S/.lake/build/bin; M=$B/mochi; LF=$B/leanfacts
export LEAN_SYSROOT=$(cd "$S" && lean --print-prefix); unset LEAN_PATH
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
hasnt() { printf '%s\n' "$1" | grep -q -- "$2" && fail "did not expect '$2' in: $1"; true; }
# the harness's own build of workspace $1 in hb/$1: its files, built here
hbuild() { mkdir -p "hb/$1"; rsync -a --delete --exclude .lake --exclude .mochi "ws/$1/" "hb/$1/"
  (cd "hb/$1" && lake build >/dev/null 2>&1) || fail "lake build of $1"; }
check() { set +e; out=$($LF . statements "$1" "hb/$1" 2>&1); rc=$?; set -e; }
thms() { printf "import W.Defs\n\ntheorem good_one : IsGood 1 := by simp [IsGood]\n\ntheorem three_eq : three = 3 := rfl\n\ntheorem two : $2 := $3\n" > "ws/$1/W/Thms.lean"; }

mkdir -p src/W
printf 'name = "w"\ndefaultTargets = ["W"]\n\n[[lean_lib]]\nname = "W"\n' > src/lakefile.toml
cp "$S/lean-toolchain" src/
printf 'def IsGood (n : Nat) : Prop := 0 < n\n\ndef three : Nat := 3\n' > src/W/Defs.lean
printf 'import W.Defs\n\ntheorem good_one : IsGood 1 := by unfold IsGood; decide\n\ntheorem three_eq : three = 3 := rfl\n\ntheorem two : 2 = 2 := rfl\n' > src/W/Thms.lean
printf 'import W.Thms\n' > src/W.lean
$M init >/dev/null; $M snapshot --agent setup src >/dev/null
$M workspace new mainb --base head >/dev/null; $M workspace new w --base head >/dev/null
printf 'pin good_one\npin three_eq\npin two\n' > .mochi/pinned
hbuild mainb
$LF . write >/dev/null 2>&1 || fail "leanfacts write (main's facts and the base file)"
$LF . nodes-main hb/mainb >/dev/null 2>&1 || fail "nodes-main"

# no build yet: cannot say
mkdir -p hb/w; check w; [ "$rc" = 4 ] || fail "no build: exit $rc, expected 4: $out"; has "$out" '"fallback"'
hbuild w
check w; [ "$rc" = 0 ] || fail "no change: exit $rc: $out"; has "$out" '"pinned_changed":\[\]'

# a proof-only change
thms w '2 = 2' 'rfl'
check w; [ "$rc" = 4 ] || fail "a build of other sources: exit $rc, expected 4: $out"
hbuild w
check w; [ "$rc" = 0 ] || fail "proof-only: exit $rc: $out"; has "$out" '"pinned_changed":\[\]'
printf '\n' >> ws/w/W/Thms.lean; printf '\n' >> hb/w/W/Thms.lean
check w; [ "$rc" = 4 ] || fail "stale build: exit $rc, expected 4: $out"
hbuild w

# the facts from the .olean files are the elaborator's
$B/factscheck olean hb/w > fc.out 2>&1 || { cat fc.out; fail "factscheck olean"; }
has "$(cat fc.out)" '0 differ$'

# a weaker definition, the statement's text unchanged; the workspace's own
# build stays the old one: only the harness's counts
(cd ws/w && lake build >/dev/null 2>&1)
printf 'def IsGood (n : Nat) : Prop := True\n\ndef three : Nat := 3\n' > ws/w/W/Defs.lean
hbuild w
check w; [ "$rc" = 3 ] || fail "weaker definition: exit $rc: $out"
has "$out" '"pinned_changed":\["good_one"\]'; hasnt "$out" 'three_eq'; hasnt "$out" '"two"'
# approved: not reported
printf 'pin good_one\npin three_eq\npin two\napprove good_one\n' > .mochi/pinned
check w; [ "$rc" = 0 ] || fail "approved: exit $rc: $out"
printf 'pin good_one\npin three_eq\npin two\n' > .mochi/pinned

# mochi land runs it, on the harness's build
export MOCHI_LEANFACTS=$LF MOCHI_LEAN_BUILDS=$T/hb
land=$($M land --agent t --intent weaker w --json 2>land.err) || true
has "$land" '"pinned_changed":\["good_one"\]'; has "$land" '"fingerprint":true'; has "$land" '"how":"exact"'
has "$(cat land.err)" 'statement check (fingerprints)'

# main moved and its nodes were not promoted: land falls back to elaborating
$M workspace new w2 --base head >/dev/null
thms w2 'True' 'trivial'
land=$($M land --agent t --intent weaker w2 --json 2>land.err) || true
has "$(cat land.err)" 'fingerprints could not say'; has "$(cat land.err)" 'statement check (elaborated)'
has "$land" '"pinned_changed":\["two"\]'; has "$land" '"fingerprint":false'

# after a landing that is not promoted, main's facts and nodes are made
# again (the harness does this); a clean landing, then promote: the fast path stays
$M workspace new w3 --base head >/dev/null
hbuild w3; $LF . nodes-main hb/w3 >/dev/null 2>&1 || fail "nodes-main after landings"
$LF . write >/dev/null 2>&1 || fail "main's facts after landings"
printf '\n-- a comment\n' >> ws/w3/W/Defs.lean
hbuild w3
land=$($M land --agent t --intent comment w3 --json 2>land.err) || fail "clean landing: $land $(cat land.err)"
has "$land $(cat land.err)" '"fingerprint":true'; has "$land" '"ok":true'
unset MOCHI_LEANFACTS MOCHI_LEAN_BUILDS
$LF . promote w3 >/dev/null 2>&1 || fail "promote"
$M workspace new w4 --base head >/dev/null; hbuild w4
check w4; [ "$rc" = 0 ] || fail "after promote: exit $rc: $out"

# a landing that touches no Lean file (a note, as a claim or the board would): main's nodes and facts
# are relabelled, not rebuilt
$M workspace new w5 --base head >/dev/null; printf 'notes\n' > ws/w5/NOTES.md
$M land --agent t --intent notes w5 --json >/dev/null 2>&1 || fail "notes landing"
$M workspace new w6 --base head >/dev/null; hbuild w6
check w6; [ "$rc" = 0 ] || fail "after a landing with no Lean file: exit $rc: $out"

echo "fingerprint statement check: ok"
