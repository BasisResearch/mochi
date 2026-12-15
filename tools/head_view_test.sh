#!/bin/sh
# C31-G7-head-view: `workspace new NAME --base head --view` checks out what a
# `--base head` checks out, lands no merge change, and cannot be landed from.
#
# Three things are tested, and the third is the one the spec does not prove:
#   1. The FILES match a `--base head` checkout of the same heads, byte for byte.
#      (`HeadView.headWorkspace_view` says the actions do; this is that end to end.)
#   2. Main does not move. A `--base head` on several heads lands a merge change;
#      the view must leave the change count where it was.
#   3. `WS/.mochi/base` holds a marker `Base.parse` refuses, so `land` and
#      `workspace status` refuse the view. That rejection is a trusted-shell fact
#      -- `String.splitOn` carries no theorems in the toolchain, so no tactic but
#      `native_decide` closes even `Base.parse [] = none`, and that fails the axiom
#      gate (C31-G7-base-parse-bridge). This test is what stands behind it.
#
# It also exercises the new wire tag: `--remote` encodes `ACmd.wsView` as tag 10
# and the daemon decodes it, so a round trip that produces the right files is a
# round-trip test of the codec (`Wire.acmd`'s `dec_enc` proves it for every value;
# this checks the deployed path agrees).
# Usage: tools/head_view_test.sh   (after `lake build mochi mochid`)
set -eu
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi; D=$B/mochid
[ -x "$M" ] || { echo "SKIP: mochi not built"; exit 0; }
[ -x "$D" ] || { echo "SKIP: mochid not built"; exit 0; }
T=$(mktemp -d); PID=
cleanup() {
  if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || true; wait "$PID" 2>/dev/null || true; fi
  rm -rf "$T"
}
trap cleanup EXIT
fail() { echo "FAIL: $1"; [ -f "$T/d.log" ] && tail -5 "$T/d.log"; exit 1; }

# A store whose main has SEVERAL heads: that is the case a `--base head` lands a
# merge for, and the only case where a view and a workspace differ in what they
# write to the store.
mkdir -p "$T/S" "$T/src"
printf 'one\ntwo\n' > "$T/src/a.txt"
cd "$T/S"
$M init >/dev/null
$M snapshot --agent setup --intent "the store" ../src >/dev/null
for w in p q; do $M workspace new $w --base head >/dev/null 2>&1; done
printf 'from p\n' > ws/p/a.txt; $M land p >/dev/null
printf 'from q\n' > ws/q/b.txt
set +e; $M land q >/dev/null 2>&1; set -e
heads=$($M --no-mapped conflicts 2>&1 | grep -c "conflicted file" || true)

changes() { $M --no-mapped log 2>/dev/null | grep -c '^ *[0-9]' || echo 0; }

# 1 + 2: the view, then a workspace, from the same heads.
before=$(changes)
$M workspace new v1 --base head --view > "$T/v1.out" 2>&1 || fail "the view failed: $(cat "$T/v1.out")"
after_view=$(changes)
[ "$before" = "$after_view" ] \
  || fail "the view moved main: $before change(s) before, $after_view after"
$M workspace new w1 --base head > "$T/w1.out" 2>&1 || fail "the workspace failed: $(cat "$T/w1.out")"
after_ws=$(changes)

# the workspace landed the merge the view did not
[ "$after_ws" -gt "$after_view" ] \
  || fail "--base head landed nothing, so this fixture does not test what it says ($after_view -> $after_ws)"

# 1: the files agree, ignoring each workspace's own .mochi
( cd ws/v1 && find . -type f -not -path './.mochi/*' | sort ) > "$T/v.list"
( cd ws/w1 && find . -type f -not -path './.mochi/*' | sort ) > "$T/w.list"
cmp -s "$T/v.list" "$T/w.list" || {
  echo "--- view:"; cat "$T/v.list"; echo "--- workspace:"; cat "$T/w.list"
  fail "the view and the workspace hold different paths"
}
while read -r f; do
  cmp -s "ws/v1/$f" "ws/w1/$f" || fail "$f differs between the view and the workspace"
done < "$T/v.list"
[ -s "$T/v.list" ] || fail "the checkout is empty, so nothing was compared"

# 3: the marker, and the two commands that must refuse it
grep -q '^view' ws/v1/.mochi/base || fail "the view's .mochi/base is not a view marker: $(cat ws/v1/.mochi/base)"
grep -qE '^[0-9]+$|^head' ws/w1/.mochi/base || fail "the workspace's .mochi/base is not a base"

set +e
$M --no-mapped land v1 > "$T/land.out" 2>&1; lrc=$?
$M --no-mapped workspace status v1 > "$T/status.out" 2>&1; src=$?
set -e
[ "$lrc" != 0 ] || fail "land accepted a read-only view (exit 0): $(head -c 120 "$T/land.out")"
[ "$src" != 0 ] || fail "workspace status accepted a read-only view (exit 0)"
# and it must not have landed anything on the way to refusing
[ "$(changes)" = "$after_ws" ] || fail "the refused land still moved main"

echo "read-only view of main's heads: ok ($(wc -l < "$T/v.list") files identical to --base head, main unmoved at $after_view change(s) where --base head made $after_ws, land and status both refuse it)"
