#!/bin/sh
# End-to-end check of the agent workflow (C13; docs/c13-spec.md parts 2 and 4):
# workspaces from a base, `mochi land` with captured read sets (stale and
# conflict flags), `mochi conflicts`, `mochi resolve`, `workspace rm`, --json
# output and exit codes, the event log, refusals, and parallel landings.
# Usage: tools/agent_workflow_test.sh (after `lake build mochi`).
set -e
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin; M=$B/mochi; G=$B/mogi
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
# run a command, capture stdout in $out and the exit code in $rc
run() { set +e; out=$("$@" 2>/dev/null); rc=$?; set -e; }
code() { [ "$rc" = "$1" ] || fail "exit $rc, expected $1: $out"; }

mkdir src
printf 'def a():\n    return 1\n\n\ndef b():\n    return 2\n' > src/lib.py
printf 'from lib import a\nprint(a())\n' > src/main.py
$M init >/dev/null; $M snapshot --agent setup src >/dev/null

run $M workspace new alice --base 1 --json; code 0
has "$out" '"ok":true'; has "$out" '"path":"ws/alice"'; has "$out" '"base":1'
run $M workspace new bob --base 1; code 0
[ "$(cat ws/alice/.mochi/base)" = 1 ] || fail "base marker"
cmp -s ws/alice/lib.py src/lib.py || fail "checkout content"
run $M workspace new alice --base 1 --json; code 1; has "$out" '"ok":false'
run $M workspace new x --base 9; code 1
run $M workspace new ../x --base 1; code 1
run $M land src; code 1
run $M frobnicate; code 2

# alice changes lib.py; bob read lib.py (captured) and changes main.py: bob is stale
sed -i.bak 's/return 1/return 10/' ws/alice/lib.py; rm ws/alice/lib.py.bak
echo lib.py > ws/bob/.mochi/reads; echo main.py >> ws/bob/.mochi/reads
printf 'from lib import a\nprint(a() + 1)\n' > ws/bob/main.py
run $M land alice --json; code 0; has "$out" '"flags":\["clean"\]'
run $M land bob --json; code 3
has "$out" '"flags":\["stale"\]'; has "$out" '"stale":\[{"change":2,"workspace":"alice","paths":\["lib.py"\]}\]'
has "$out" '"reads":\["lib.py","main.py"\]'
[ ! -s ws/bob/.mochi/reads ] || fail "captured reads not cleared"
[ "$(cat ws/bob/.mochi/base)" = 3 ] || fail "base moves to the landed change"
run $M conflicts --json; code 4; has "$out" '"open":\["L3"\]'

# both edit b() on their own bases: a conflict
sed -i.bak 's/return 2/return 20/' ws/alice/lib.py; rm ws/alice/lib.py.bak
sed -i.bak 's/return 2/return 30/' ws/bob/lib.py; rm ws/bob/lib.py.bak
echo lib.py > ws/bob/.mochi/reads
run $M land alice; code 0
run $M land bob; code 3; has "$out" "conflicted: lib.py"
run $M conflicts; code 4; has "$out" "F1 conflicted file: lib.py"; has "$out" "L5 flagged"

# the resolver: head workspace with both sides, resolve, land
run $M workspace new res --base head --json; code 0; has "$out" '"conflicted":\["lib.py"\]'
[ -f ws/res/.mochi/conflicts/lib.py.4 ] && [ -f ws/res/.mochi/conflicts/lib.py.5 ] || fail "conflict sides"
grep -q 'return 30' ws/res/.mochi/conflicts/lib.py.5 || fail "side content"
has "$(cat ws/res/.mochi/base)" "^6$"    # based on the change merge-heads landed on both heads
# main moves while the resolver works: the resolver still lands (never refused)
echo z > ws/alice/z.txt; run $M land alice; code 0
run $M resolve F9 --workspace res; code 1
printf 'def a():\n    return 10\n\n\ndef b():\n    return 50\n' > ws/res/lib.py
printf 'lib.py\nmain.py\n' > ws/res/.mochi/reads
run $M resolve F1 L3 L5 --workspace res --json; code 0
has "$out" '"resolved":\["F1","L3","L5"\]'; has "$out" '"open":\[\]'
run $M conflicts; code 0
has "$out" "L3 flagged: change 3 (by bob): stale; resolved by change 8"
[ "$($M show lib.py | tail -1)" = "    return 50" ] || fail "resolved content"

# a head workspace lands even if main moved meanwhile (it is based on a merge change)
run $M workspace new carol --base 8; code 0
run $M workspace new dave --base 8; code 0
echo '# c' >> ws/carol/main.py; run $M land carol; code 0
echo '# d' > ws/dave/d.txt; run $M land dave; code 0
run $M workspace new res2 --base head --json; code 0; has "$out" '"base":11'
echo '# e' > ws/carol/e.txt; run $M land carol; code 0
echo '# r' >> ws/res2/lib.py; run $M land res2; code 0
[ "$($M show main.py | tail -1)" = "# c" ] || fail "res2 undid carol's change"
[ "$($M show lib.py | tail -1)" = "# r" ] || fail "res2's change"

# mogi export: main as a git commit, checked by reading it back
git init -q g
run $G export g --json; code 0; has "$out" '"ok":true'; has "$out" '"branch":"mochi-main"'
[ "$(git -C g show mochi-main:lib.py | tail -1)" = "# r" ] || fail "exported lib.py"
[ "$(git -C g ls-tree -r --name-only mochi-main | sort | tr '\n' ' ')" = "d.txt e.txt lib.py main.py z.txt " ] || fail "exported files"
run $G export g --branch final; code 0
run $G export g --branch ../x; code 2

# workspace rm
run $M workspace rm alice --json; code 0; [ ! -d ws/alice ] || fail "rm"
run $M workspace rm alice; code 1

# parallel landings: the lock serializes them; every change lands once
for i in 1 2 3 4 5 6 7 8; do run $M workspace new p$i --base 13; code 0; echo "p$i" > ws/p$i/p$i.txt; done
for i in 1 2 3 4 5 6 7 8; do $M land p$i >/dev/null & done; wait
n=$($M log | wc -l | tr -d ' '); [ "$n" = 21 ] || fail "parallel landings: $n changes on main"
for i in 1 2 3 4 5 6 7 8; do [ "$($M show p$i.txt)" = "p$i" ] || fail "parallel landing p$i"; done
# merge-heads directly (the checkpointed command path): one change on all eight heads, no edits
run $M merge-heads --agent lead; code 0; has "$out" "change 22 landed"
has "$($M log | tail -1)" "change 22 deps \[12, 14, 15, 16, 17, 18, 19, 20, 21\] by lead merge heads (0 edits)"

# the event log: one JSON object per line, with the kinds and workspaces
E=.mochi/events.jsonl
[ "$(grep -c '"event":"land"' $E)" = 18 ] || fail "land events"
grep -q '"event":"flag","workspace":"bob","change":3,"flag":"stale"' $E || fail "flag event"
grep -q '"event":"conflict","workspace":"bob","change":5,"path":"lib.py"' $E || fail "conflict event"
grep -q '"event":"resolve","workspace":"res","change":8,"ids":\["F1","L3","L5"\],"resolved":\["F1","L3","L5"\]' $E || fail "resolve event"
grep -q '"event":"workspace_rm","workspace":"alice"' $E || fail "rm event"
if command -v python3 >/dev/null; then
  python3 -c "import json,sys; [json.loads(l) for l in open('$E')]" || fail "event log is not JSONL"
fi
# exporting a conflicted main is refused
run $M workspace new y1 --base 22; code 0; run $M workspace new y2 --base 22; code 0
echo y1 > ws/y1/yy.txt; echo y2 > ws/y2/yy.txt
run $M land y1; code 0; run $M land y2; code 3
run $G export g; code 1
# C14 P6: sorry obligations as a claimable queue (a fresh repository)
mkdir q && cd q && mkdir src
printf 'namespace Demo\n\ntheorem one : 1 = 1 := by\n  sorry\n\ntheorem two : 2 = 2 := by\n  sorry\n\nend Demo\n' > src/Demo.lean
$M init >/dev/null; $M snapshot src >/dev/null
run $M obligations --json; code 4; has "$out" '"decl":"Demo.one"'; has "$out" '"holder":null'
O=$(printf '%s' "$out" | python3 -c "import json,sys; print(json.load(sys.stdin)['obligations'][0]['id'])")
for a in a1 a2 a3 a4; do $M claim "$O" --workspace $a --json > claim.$a 2>/dev/null & done; wait
[ "$(cat claim.a1 claim.a2 claim.a3 claim.a4 | grep -c '"ok":true')" = 1 ] || fail "exactly one claim wins"
W=$(cat claim.a1 claim.a2 claim.a3 claim.a4 | grep '"ok":true' | python3 -c "import json,sys; print(json.load(sys.stdin)['holder'])")
run $M obligations --json; has "$out" "\"holder\":\"$W\""
other=a1; [ "$W" = a1 ] && other=a2
run $M release "$O" --workspace $other; code 1
run $M release "$O" --workspace "$W" --json; code 0; has "$out" '"holder":null'
run $M claim "$O" --workspace $other; code 0
run $M claim Nope@0 --workspace a1; code 1
run $M workspace new w --base 1; code 0
sed -i.bak '4s/  sorry/  rfl/' ws/w/Demo.lean; rm ws/w/Demo.lean.bak
run $M land w; code 0
run $M obligations --json; code 4; has "$out" '"decl":"Demo.two"'
printf '%s' "$out" | grep -q '"decl":"Demo.one"' && fail "a proved obligation is still open"
grep -q '"event":"claim"' .mochi/events.jsonl && grep -q '"event":"release"' .mochi/events.jsonl || fail "queue events"
cd ..
# C14 P5: declaration-level staleness (a fresh repository)
mkdir p5 && cd p5 && mkdir src
printf 'namespace D\n\ndef foo : Nat := 1\n\ntheorem t : foo = 1 := by\n  rfl\n\ntheorem u : 2 = 2 := by\n  rfl\n\nend D\n' > src/D.lean
$M init >/dev/null; $M snapshot src >/dev/null
for w in a b c; do run $M workspace new $w --base 1; code 0; done
sed -i.bak 's/def foo : Nat := 1/def foo : Nat := 0 + 1/' ws/a/D.lean
sed -i.bak '6s/  rfl/  simp [foo]/' ws/b/D.lean
sed -i.bak '9s/  rfl/  exact rfl/' ws/c/D.lean
rm -f ws/*/D.lean.bak
run $M land a --json; code 0; has "$out" '"decl_stale":\[\]'
run $M land b --json; code 3; has "$out" '"decl_stale":\[{"change":2,"workspace":"a","decls":\["D.foo"\]}\]'
run $M land c --json; code 0; has "$out" '"decl_stale":\[\]'
grep -q '"flag":"decl-stale"' .mochi/events.jsonl || fail "decl-stale event"
cd ..
# C14 P4: two proofs of the same statement do not leave a conflict (a fresh repository)
mkdir p4 && cd p4 && mkdir src
printf 'namespace D\n\ntheorem one : 1 + 1 = 2 := by\n  sorry\n\ntheorem two : 2 = 2 := by\n  sorry\n\ndef k : Nat := 1\n\nend D\n' > src/D.lean
$M init >/dev/null; $M snapshot src >/dev/null
for w in a b c d e; do run $M workspace new $w --base 1; code 0; done
sed -i.bak '4s/  sorry/  rfl/' ws/a/D.lean
sed -i.bak '4s/  sorry/  norm_num/' ws/b/D.lean
sed -i.bak '7s/  sorry/  exact rfl/' ws/c/D.lean
sed -i.bak 's/def k : Nat := 1/def k : Nat := 2/' ws/d/D.lean
sed -i.bak 's/def k : Nat := 1/def k : Nat := 3/' ws/e/D.lean
rm -f ws/*/D.lean.bak
run $M land a; code 0; run $M land c; code 0
run $M land b --json; code 0; has "$out" '"flags":\["clean"\]'
has "$out" '"p4_dropped":\[{"path":"D.lean","theorem":"D.one"}\]'
[ "$($M show D.lean | sed -n 4p)" = "  rfl" ] || fail "p4 kept the first-landed proof"
[ "$($M show D.lean | sed -n 7p)" = "  exact rfl" ] || fail "p4 kept the other theorem's proof"
run $M conflicts; code 0
# a definition conflict is not proof-irrelevant: it stays for the resolver
run $M land d; code 0; run $M land e --json; code 3; has "$out" '"p4_dropped":\[\]'
run $M conflicts; code 4; has "$out" "conflicted file: D.lean"
grep -q '"event":"p4","workspace":"b"' .mochi/events.jsonl || fail "p4 event"
cd ..

# reads of a file that was conflicted and then re-created by a resolve show its path
mkdir -p "$T/sk/src/d" && cd "$T/sk"
printf 'a\nb\n' > src/d/F.txt; printf 'x\n' > src/G.txt
run $M init; run $M snapshot src
for w in a b c e; do run $M workspace new $w --base 1; done
printf 'a1\nb\n' > ws/a/d/F.txt; printf 'a2\nb\n' > ws/b/d/F.txt
run $M land a; run $M land b; code 3
echo y >> ws/c/G.txt; run $M land --read d/F.txt --json c; has "$out" '"reads":\["d/F.txt"\]'
run $M workspace new r --base head; printf 'a12\nb\n' > ws/r/d/F.txt
run $M resolve F5 L3 --workspace r --read d/F.txt; code 0
echo z >> ws/e/G.txt; run $M land --read d/F.txt --json e
has "$out" '"reads":\["d/F.txt"\]'; has "$out" '"paths":\["d/F.txt"\]'
run $M land --read d/F.txt e; ! printf '%s' "$out" | grep -q "removed file" || fail "showKey printed a removed-file placeholder"
grep -q "removed file" .mochi/events.jsonl && fail "event log has a removed-file placeholder"
cd ..
# C17: the elaborated-facts gate (P1-P3; docs/proof-plan-c17.md). `leanfacts`
# elaborates and writes the facts, `mochi land` gates on them. Skipped when
# `leanfacts` is not built, since it links Lean's elaborator.
if [ -x "$B/leanfacts" ]; then
  LF=$B/leanfacts
  mkdir gate && cd gate && mkdir src
  cp "$B/../../../lean-toolchain" .
  printf 'namespace G\n\ntheorem key (n : Nat) : n + 0 = n := Nat.add_zero n\n\ntheorem two : 2 = 2 := rfl\n\nend G\n' > src/G.lean
  $M init >/dev/null; $M snapshot --agent setup src >/dev/null
  printf '# C17 gate policy\npin G.key\n' > .mochi/pinned
  $LF . write >/dev/null 2>&1 || fail "leanfacts write"
  # P1: weakening a pinned statement is flagged
  run $M workspace new p1 --base 1; code 0
  printf 'namespace G\n\ntheorem key (n : Nat) : 0 + n = n := Nat.zero_add n\n\ntheorem two : 2 = 2 := rfl\n\nend G\n' > ws/p1/G.lean
  $LF . write p1 >/dev/null 2>&1 || fail "leanfacts write p1"
  run $M land p1 --json; code 3
  has "$out" '"how":"exact"'; has "$out" '"pinned_changed":\["G.key"\]'
  grep -q '"event":"gate","workspace":"p1"' .mochi/events.jsonl || fail "gate event"
  grep -q '"flag":"gate"' .mochi/events.jsonl || fail "gate flag event"
  # the exact verdict recomputed from the store agrees
  set +e; $LF . gate >/dev/null 2>&1; rc=$?; set -e
  [ "$rc" = 3 ] || fail "leanfacts gate exit $rc, expected 3"
  # P2 and P3: a proof replaced by `sorry` gains sorryAx and loses the theorem
  $LF . write >/dev/null 2>&1
  run $M workspace new p2 --base 2; code 0
  printf 'namespace G\n\ntheorem key (n : Nat) : 0 + n = n := Nat.zero_add n\n\ntheorem two : 2 = 2 := by sorry\n\nend G\n' > ws/p2/G.lean
  $LF . write p2 >/dev/null 2>&1
  run $M land p2 --json; code 3
  has "$out" '"new_axioms":\[{"decl":"G.two","axiom":"sorryAx"}\]'
  has "$out" '"theorems_lost":\["G.two"\]'
  # an unrelated change passes
  $LF . write >/dev/null 2>&1
  run $M workspace new p3 --base 3; code 0
  printf 'namespace G\n\ntheorem key (n : Nat) : 0 + n = n := Nat.zero_add n\n\ntheorem two : 2 = 2 := by sorry\n\ntheorem three : 3 = 3 := rfl\n\nend G\n' > ws/p3/G.lean
  $LF . write p3 >/dev/null 2>&1
  run $M land p3 --json; code 0; has "$out" '"ok":true'
  has "$out" '"gate":{"how":"exact","ok":true'
  # an approval lets a pinned statement change
  printf 'pin G.key\napprove G.key\n' > .mochi/pinned
  $LF . write >/dev/null 2>&1
  run $M workspace new p4 --base 4; code 0
  printf 'namespace G\n\ntheorem key (n : Nat) : n + 0 = n := Nat.add_zero n\n\ntheorem two : 2 = 2 := by sorry\n\ntheorem three : 3 = 3 := rfl\n\nend G\n' > ws/p4/G.lean
  $LF . write p4 >/dev/null 2>&1
  run $M land p4 --json; code 0; has "$out" '"pinned_changed":\[\]'
  # stale facts are reported, not used
  run $M workspace new p5 --base 5; code 0
  printf 'namespace G\n\ntheorem key (n : Nat) : n + 0 = n := Nat.add_zero n\n\nend G\n' > ws/p5/G.lean
  $LF . write p5 >/dev/null 2>&1
  run $M land p5 --json; code 0; has "$out" '"how":"stale-facts"'
  # without a policy the gate is off
  printf '' > .mochi/pinned
  run $M workspace new p6 --base 6; code 0
  printf 'namespace G\n\ntheorem key (n : Nat) : 0 + n = n := Nat.zero_add n\n\nend G\n' > ws/p6/G.lean
  run $M land p6 --json; code 0; has "$out" '"how":"off"'
  cd ..
  echo "C17 gate: ok"
fi

echo "agent workflow: ok"
