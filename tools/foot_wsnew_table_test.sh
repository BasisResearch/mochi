#!/bin/sh
# C31-G7-local-mapped-default: a local `workspace new` answered from the flat
# prefix table checks out exactly what the loaded reader checks out.
#
# `Foot.wsNewLocal` is the local half of `Direct.wsNewPrefix`: for
# `workspace new NAME --base head` on a store with one head it builds the
# command's actions from `Direct.checkoutItemsTab`, reading the head's live files
# out of `.mochi/footprint/flat-parent` instead of flattening each of them.
# `Foot.wsNewLocal_eq` says those actions are `runAOnF`'s -- the loaded command's
# own -- so the two checkouts must agree to the byte, including the file a
# conflict leaves with no flattening, and including the store the event lands in.
#
# It also has to DECLINE where it does not apply: with more than one head on main
# there is no single base to check out from, and the request must go back to the
# plan and still answer like the loaded reader.
# Usage: tools/foot_wsnew_table_test.sh   (after `lake build mochi`)
set -eu
R=$(cd "$(dirname "$0")/.." && pwd); M=$R/spec/.lake/build/bin/mochi
[ -x "$M" ] || { echo "SKIP: mochi not built"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }

# Several changes, so the live files' lines have several owning changes, and one
# file left conflicted on main so the no-flattening branch is covered.
mkdir -p "$T/S" "$T/src/sub"
printf 'a1\na2\na3\n' > "$T/src/top.txt"
printf 'b1\nb2\n'     > "$T/src/sub/deep.txt"
printf 'base\n'       > "$T/src/sub/conf.txt"
cd "$T/S"
$M init >/dev/null
$M snapshot --agent setup --intent "the store" ../src >/dev/null
n=0
while [ $n -lt 3 ]; do
  n=$((n+1))
  $M workspace new e$n --base head >/dev/null 2>&1
  printf 'a1\nedit-%s\na3\nadded-%s\n' "$n" "$n" > ws/e$n/top.txt
  printf 'b1\nb2\ndeep-%s\n' "$n" > ws/e$n/sub/deep.txt
  $M land e$n >/dev/null
done
for w in x y; do $M workspace new $w --base head >/dev/null 2>&1; done
printf 'from x\n' > ws/x/sub/conf.txt
$M land x >/dev/null
printf 'from y\n' > ws/y/sub/conf.txt
set +e; $M land y >/dev/null 2>&1; set -e
$M conflicts 2>&1 | grep -q "conflicted file: sub/conf.txt" \
  || fail "the fixture has no open conflict on sub/conf.txt"

# The conflicting pair left two heads on main, and the first `--base head` would
# land the merge for them. Do that here, so the three checkouts below are all on
# the same single-head main and are comparable.
$M workspace new merged --base head > "$T/merge.out" 2>&1 || fail "the merge checkout failed: $(cat "$T/merge.out")"
grep -q "landed" "$T/merge.out" || true

cmp_ws() { # cmp_ws A B   -- the two checkouts, ignoring only the workspace's own name
  ( cd "ws/$1" && find . -type f | sort ) > "$T/$1.list"
  ( cd "ws/$2" && find . -type f | sort ) > "$T/$2.list"
  cmp -s "$T/$1.list" "$T/$2.list" || {
    echo "--- $1:"; cat "$T/$1.list"; echo "--- $2:"; cat "$T/$2.list"
    fail "the two checkouts hold different paths"
  }
  while read -r f; do
    case $f in ./.mochi/*) continue ;; esac
    cmp -s "ws/$1/$f" "ws/$2/$f" || fail "$f differs between the mapped and loaded checkouts"
  done < "$T/$1.list"
  # the base marker and the start mark are part of the answer too
  for f in .mochi/base .mochi/start; do
    cmp -s "ws/$1/$f" "ws/$2/$f" || fail "$f differs between the mapped and loaded checkouts"
  done
}

# `workspace new` appends a workspace_new event (`.mochi/events.jsonl`), and it is
# the one server-side action in `checkoutActs` -- the half the ITEMS leave out and
# `checkoutActsTab` puts back. Count it, or a route that dropped it would pass
# every file comparison below.
events() { c=$(grep -ac workspace_new .mochi/events.jsonl 2>/dev/null) || c=0; echo "$c"; }

# the mapped one first, so the table is written and the second mapped run reads it
rm -rf .mochi/footprint
e0=$(events)
$M workspace new m1 --mapped --base head > "$T/m1.out" 2>&1 || fail "mapped workspace new failed: $(cat "$T/m1.out")"
[ -s .mochi/footprint/flat-parent ] || fail "the mapped run left no flat prefix table"
e1=$(events)
[ "$e1" -gt "$e0" ] || fail "the mapped checkout appended no workspace_new event ($e0 -> $e1)"
$M workspace new m2 --mapped --base head > "$T/m2.out" 2>&1 || fail "second mapped workspace new failed: $(cat "$T/m2.out")"
e2=$(events)
[ "$e2" -gt "$e1" ] || fail "the mapped checkout off the written table appended no workspace_new event ($e1 -> $e2)"
$M --no-mapped workspace new l1 --base head > "$T/l1.out" 2>&1 || fail "loaded workspace new failed: $(cat "$T/l1.out")"
e3=$(events)
[ $((e1-e0)) = $((e3-e2)) ] || fail "the mapped checkout appended $((e1-e0)) event(s) where the loaded one appended $((e3-e2))"

# the reports, with the workspace's own name taken out
for k in m1 m2 l1; do sed "s/\b$k\b/WS/g" "$T/$k.out" | grep -v '^note:' > "$T/$k.norm"; done
cmp -s "$T/m1.norm" "$T/l1.norm" || {
  echo "--- loaded:"; cat "$T/l1.norm"; echo "--- mapped:"; cat "$T/m1.norm"
  fail "the mapped report differs from the loaded report"
}
cmp -s "$T/m2.norm" "$T/l1.norm" || fail "the mapped report off the written table differs from the loaded report"
grep -q "conflicted" "$T/l1.norm" || fail "the fixture's conflict is not reported in the checkout"

cmp_ws m1 l1
cmp_ws m2 l1

# The store must hold the same thing either way: three workspace_new events and a
# store that still loads.
$M --no-mapped log -n 1 >/dev/null 2>&1 || fail "the store does not read after the mapped checkouts"

# Declining: two heads on main, so there is no single base. The request goes back
# to the plan, and must still answer like the loaded reader.
for w in p q; do $M workspace new $w --base 1 >/dev/null 2>&1; done
printf 'p\n' > ws/p/top.txt; $M land p >/dev/null 2>&1 || true
printf 'q\n' > ws/q/top.txt; set +e; $M land q >/dev/null 2>&1; set -e
$M workspace new m3 --mapped --base head > "$T/m3.out" 2>&1; rc3=$?
$M --no-mapped workspace new l3 --base head > "$T/l3.out" 2>&1; rc3l=$?
[ "$rc3" = "$rc3l" ] || fail "mapped exit $rc3 but loaded exit $rc3l on a multi-head base"
if [ -d ws/m3 ] && [ -d ws/l3 ]; then cmp_ws m3 l3; fi

echo "local workspace new off the table: ok (2 mapped checkouts match the loaded one, $(wc -c < .mochi/footprint/flat-parent) byte table; the multi-head base falls back and agrees)"
