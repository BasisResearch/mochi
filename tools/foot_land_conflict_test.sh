#!/bin/sh
# An overlapping proposal stays private. Readers must preserve the accepted bytes.
. "$(dirname "$0")/fuzz/checked_store.sh"
set -e
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
M=$B/mochi; FC=$B/footcheck_p4
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }

# The conflicted file sits in a subdirectory on purpose: footcheck_p4's `editOne`
# only edits single-component paths, so every case it builds writes top.txt and
# never sub/conf.txt. The landing therefore never touches the conflict's path.
mkdir -p src/sub
printf 'one\ntwo\nthree\n' > src/top.txt
printf 'base\n' > src/sub/conf.txt
checked_store "$M" . src || exit 2

for w in a b; do $M workspace new $w --base head >/dev/null; done
printf 'from a\n' > ws/a/sub/conf.txt
$M land a >/dev/null
printf 'from b\n' > ws/b/sub/conf.txt
stale_proposal "$M" . b sub/conf.txt
$M workspace new ok --base head >/dev/null
cmp ws/a/sub/conf.txt ws/ok/sub/conf.txt
set +e; out=$($FC . ws/ok 2>&1); rc=$?; set -e
printf '%s\n' "$out" | grep -q "mismatches 0" || {
  printf '%s\n' "$out" | tail -25
  fail "the footprint plan and the loaded plan disagree after private refusal"; }
[ "$rc" = 0 ] || fail "footcheck_p4 exit $rc"
printf '%s\n' "$out" | grep -q "cases 3" || fail "expected three cases"
echo "foot land after private refusal: ok"
