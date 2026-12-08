#!/bin/sh
# End-to-end check of C15c's typed merges (docs/proof-plan-fields.md, W1-W3):
# `mochi land` reports which *fields* of lean-toolchain and lake-manifest.json
# conflict, from the change's base, main and the workspace through
# `Fields.hist3` and the kind's own `conflictKeys`.
#
#   * two agents bumping different dependencies: no field conflict, and (on
#     the layout Lake writes, one field per line) no line conflict either, so
#     main ends with both bumps;
#   * the same dependency to different revisions: that one field, with both
#     sides' values, and no other field;
#   * the same dependency to the same revision: no field conflict, though the
#     lines kind conflicts (two concurrent inserts of equal text are two
#     atoms) — the case where the typed verdict says the conflict is not real;
#   * two different toolchain bumps: the `toolchain` field;
#   * a file that does not parse as a typed document is reported, never
#     silently merged.
#
# Usage: tools/fields_land_test.sh (after `lake build mochi`).
set -e
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin; M=$B/mochi
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
hasnt() { printf '%s\n' "$1" | grep -q -- "$2" && fail "did not expect '$2' in: $1"; return 0; }
run() { set +e; out=$("$@" 2>/dev/null); rc=$?; set -e; }
fields() { printf '%s' "$1" | grep -o '"field":"[^"]*"' | sort | tr '\n' ' '; }

# a manifest in the pretty-printed form Lake itself writes (so the typed read
# goes through `manifestOfFile`, which strips the whitespace and then checks
# the file against the canonical encoding of what it parsed).
# $1 batteries rev, $2 plausible rev
man() {
  printf '{"version": "1.1.0",\n "packagesDir": ".lake/packages",\n "packages":\n [{"url": "https://github.com/x/batteries",\n   "type": "git",\n   "subDir": null,\n   "rev": "%s",\n   "name": "batteries",\n   "inputRev": "main"},\n  {"url": "https://github.com/x/plausible",\n   "type": "git",\n   "subDir": null,\n   "rev": "%s",\n   "name": "plausible",\n   "inputRev": "main"}],\n "name": "spec",\n "lakeDir": ".lake"}\n' "$1" "$2"
}

# a canonical (whitespace-free) manifest, which `manifestOf` also reads
canonman() {
  printf '{"version":"1.1.0","packagesDir":".lake/packages","name":"spec","lakeDir":".lake","packages":[{"url":"https://github.com/x/batteries","rev":"%s","name":"batteries","inputRev":"main"}]}' "$1"
}

# a fresh repository with a manifest, a toolchain and a Lean file
fresh() {
  rm -rf "$T/$1"; mkdir -p "$T/$1/src"; cd "$T/$1"
  man aaaa bbbb > src/lake-manifest.json
  echo 'leanprover/lean4:v4.34.1' > src/lean-toolchain
  printf 'def a : Nat := 1\n' > src/A.lean
  $M init >/dev/null; $M snapshot --agent setup src >/dev/null
  $M workspace new one --base 1 >/dev/null; $M workspace new two --base 1 >/dev/null
}

# ---- different dependencies: no field conflict ----
fresh diffdeps
man cccc bbbb > ws/one/lake-manifest.json          # one bumps batteries
man aaaa dddd > ws/two/lake-manifest.json          # two bumps plausible
run $M land one --json; [ "$rc" = 0 ] || fail "one: exit $rc: $out"
has "$out" '"field_conflicts":\[\]'
run $M land two --json
has "$out" '"field_conflicts":\[\]'                # the typed merge is clean …
has "$out" '"conflicts":\[\]'                      # … and so, on Lake's layout, is the lines merge
hasnt "$out" '"field":'
# the report carries the merged manifest, which is what a resolver writes
has "$out" '"field_merged":\[{"path":"lake-manifest.json"'
has "$out" 'cccc'; has "$out" 'dddd'
[ "$rc" = 0 ] || fail "two: expected a clean landing, exit $rc: $out"
# main has both bumps
run $M show lake-manifest.json; has "$out" 'cccc'; has "$out" 'dddd'


# ---- the same dependency to different revisions: that field only ----
fresh samedep
man eeee bbbb > ws/one/lake-manifest.json
man ffff bbbb > ws/two/lake-manifest.json
run $M land one --json; has "$out" '"field_conflicts":\[\]'
run $M land two --json
[ "$rc" = 3 ] || fail "two: expected the landing to be flagged, exit $rc: $out"
has "$out" '"path":"lake-manifest.json"'
has "$out" '"field":"packages.batteries.rev"'
has "$out" '"main":"\\"eeee\\""'
has "$out" '"mine":"\\"ffff\\""'
[ "$(fields "$out")" = '"field":"packages.batteries.rev" ' ] ||
  fail "expected exactly one conflicted field, got: $(fields "$out")"
has "$out" '"field_merged":\[\]'                   # a conflicted document is not offered
# and the event log records it
grep -q '"event":"field_conflict"' .mochi/events.jsonl || fail "no field_conflict event"
grep -q '"field":"packages.batteries.rev"' .mochi/events.jsonl || fail "event has no field"

# the text report says the same (in a fresh repository: the landing above already happened)
fresh samedeptext
man eeee bbbb > ws/one/lake-manifest.json
man ffff bbbb > ws/two/lake-manifest.json
$M land one >/dev/null
run $M land two
has "$out" 'field conflict: lake-manifest.json packages.batteries.rev'
has "$out" 'main "eeee"'

# ---- the same dependency to the same revision: no field conflict ----
fresh samerev
man 9999 bbbb > ws/one/lake-manifest.json
man 9999 bbbb > ws/two/lake-manifest.json
run $M land one --json; has "$out" '"field_conflicts":\[\]'
run $M land two --json
has "$out" '"field_conflicts":\[\]'                # equal values are not a conflict
hasnt "$out" '"field":'

# ---- a dependency added on one side, another bumped on the other ----
fresh added
man cccc bbbb > ws/one/lake-manifest.json
printf '{"version":"1.1.0","packagesDir":".lake/packages","name":"spec","lakeDir":".lake","packages":[{"url":"https://github.com/x/batteries","rev":"aaaa","name":"batteries","inputRev":"main"},{"url":"https://github.com/x/plausible","rev":"bbbb","name":"plausible","inputRev":"main"},{"url":"https://github.com/x/aesop","rev":"7777","name":"aesop","inputRev":"main"}]}' > ws/two/lake-manifest.json
run $M land one --json; has "$out" '"field_conflicts":\[\]'
run $M land two --json; has "$out" '"field_conflicts":\[\]'
hasnt "$out" '"field":'

# ---- the toolchain: one field ----
fresh toolchain
echo 'leanprover/lean4:v4.35.0' > ws/one/lean-toolchain
echo 'leanprover/lean4:v4.36.0' > ws/two/lean-toolchain
run $M land one --json; has "$out" '"field_conflicts":\[\]'
run $M land two --json
[ "$rc" = 3 ] || fail "two: expected the landing to be flagged, exit $rc: $out"
has "$out" '"path":"lean-toolchain"'
has "$out" '"field":"toolchain"'
has "$out" '"main":"leanprover/lean4:v4.35.0"'
has "$out" '"mine":"leanprover/lean4:v4.36.0"'
[ "$(fields "$out")" = '"field":"toolchain" ' ] ||
  fail "expected exactly the toolchain field, got: $(fields "$out")"
has "$out" '"field_merged":\[\]'

# a clean toolchain bump offers its merged text
fresh chainmerged
echo 'leanprover/lean4:v4.39.0' > ws/one/lean-toolchain
run $M land one --json
has "$out" '"field_merged":\[{"path":"lean-toolchain","text":"leanprover/lean4:v4.39.0'

# identical toolchain bumps do not conflict
fresh samechain
echo 'leanprover/lean4:v4.37.0' > ws/one/lean-toolchain
echo 'leanprover/lean4:v4.37.0' > ws/two/lean-toolchain
run $M land one --json; has "$out" '"field_conflicts":\[\]'
run $M land two --json; has "$out" '"field_conflicts":\[\]'

# a toolchain bump and a dependency bump are different files: nothing conflicts
fresh mixed
echo 'leanprover/lean4:v4.38.0' > ws/one/lean-toolchain
man cccc bbbb > ws/two/lake-manifest.json
run $M land one --json; has "$out" '"field_conflicts":\[\]'
run $M land two --json; has "$out" '"field_conflicts":\[\]'; [ "$rc" = 0 ] || fail "mixed: exit $rc"

# ---- a file that is not a typed document is reported, not merged silently ----
fresh unparsed
printf 'not json\n' > ws/one/lake-manifest.json
run $M land one --json
has "$out" '"field_unparsed":\["lake-manifest.json"\]'
has "$out" '"field_conflicts":\[\]'

# ---- an ordinary change to a Lean file reports nothing ----
fresh plainchange
printf 'def a : Nat := 2\n' > ws/one/A.lean
run $M land one --json; [ "$rc" = 0 ] || fail "plain change: exit $rc: $out"
has "$out" '"field_conflicts":\[\]'
has "$out" '"field_unparsed":\[\]'

# ---- a repository with no typed files at all ----
rm -rf "$T/plain"; mkdir -p "$T/plain"; cd "$T/plain"
printf 'x\n' > a.txt
$M init >/dev/null; $M snapshot --agent setup . >/dev/null
$M workspace new w --base 1 >/dev/null
printf 'y\n' > ws/w/a.txt
run $M land w --json; [ "$rc" = 0 ] || fail "plain repo: exit $rc"
has "$out" '"field_conflicts":\[\]'
has "$out" '"field_unparsed":\[\]'

# ---- the canonical (whitespace-free) form is read too ----
rm -rf "$T/canon"; mkdir -p "$T/canon/src"; cd "$T/canon"
canonman aaaa > src/lake-manifest.json
$M init >/dev/null; $M snapshot --agent setup src >/dev/null
$M workspace new one --base 1 >/dev/null; $M workspace new two --base 1 >/dev/null
canonman cccc > ws/one/lake-manifest.json
canonman eeee > ws/two/lake-manifest.json
run $M land one --json; has "$out" '"field_conflicts":\[\]'
run $M land two --json
has "$out" '"field":"packages.batteries.rev"'
has "$out" '"main":"\\"cccc\\""'

echo "typed field merges: ok"
