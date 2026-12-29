#!/bin/sh
# End-to-end check of the agent workflow (C13; docs/c13-spec.md parts 2 and 4):
# workspaces from a base, `mochi land` with captured read sets (stale and
# conflict flags), `mochi conflicts`, `mochi resolve`, `workspace rm`, --json
# output and exit codes, the event log, refusals, and parallel landings.
# Usage: [MOCHI_TEST_EXPORT=0] tools/agent_workflow_test.sh   (needs python3)
#   after `lake build mochi mochid mogi` (mogi is used for the git export; without it the
#   script fails as a bare `exit 127`, because `run` sends stderr to /dev/null), and with
#   a python3 on PATH.
set -e
command -v python3 >/dev/null 2>&1 || { echo "FAIL: python3 is not on PATH, and this suite needs it (see C27-R-daemon-crash-flake); a suite that cannot run has NOT passed" >&2; exit 1; }
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin; M=$B/mochi; G=$B/mogi
HIST_CHECK=$(cd "$(dirname "$0")/remote" && pwd)/store_history_check.py
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
# run a command, capture stdout in $out and the exit code in $rc
run() { set +e; out=$("$@" 2>"$T/command.err"); rc=$?; set -e; }
code() { [ "$rc" = "$1" ] || fail "exit $rc, expected $1: $out $(cat "$T/command.err")"; }
# Historical dropped/tree states still exercise the unchanged reference model.
# Front-end resolve now rejects these atomically; explicit core plumbing constructs
# the legacy states without relying on a failed resolve to commit them.
core_fixture() {
  fixture_ws=$1; fixture_intent=$2; fixture_read=$3
  fixture_base=$(cat "ws/$fixture_ws/.mochi/base")
  run $M snapshot --on "$fixture_base" --agent "$fixture_ws" --intent "$fixture_intent" --read "$fixture_read" "ws/$fixture_ws"; code 0
  fixture_id=$(printf '%s\n' "$out" | sed -n 's/^change \([0-9][0-9]*\) submitted$/\1/p')
  [ -n "$fixture_id" ] || fail "fixture snapshot: $out"
  run $M merge "$fixture_id"; code 0
}
store_sum() { sha256sum .mochi/objects .mochi/log .mochi/events.jsonl; }
# the JSON array $2 of $1 holds exactly the paths $3, in any order. A read set's
# order is the order the client enumerated the workspace's files in, carried
# through the build graph's node numbering (`HeaderGraph.headerGraph` keeps
# `files`' order, `Search.reach` returns ascending node numbers), and nothing
# promises it: what is proved of the closure is membership
# (`BuildGraph.mem_importClosure`). So pin the set here and the root below --
# C27-R-workflowtest is what pinning the order cost.
set_is() {
  got=$(printf '%s\n' "$1" | grep -o "\"$2\":\[[^]]*\]" | head -1 |
    sed 's/^[^[]*\[//; s/\]$//' | tr -d '"' | tr ',' '\n' | sort | tr '\n' ' ')
  want=$(printf '%s\n' $3 | sort | tr '\n' ' ')
  [ "$got" = "$want" ] || fail "$2 is [$got], expected the set [$want] in: $1"
}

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
run $M conflicts --json; code 0; has "$out" '"open":\["L3"\]'

# both edit b() on their own bases: a conflict
sed -i.bak 's/return 2/return 20/' ws/alice/lib.py; rm ws/alice/lib.py.bak
sed -i.bak 's/return 2/return 30/' ws/bob/lib.py; rm ws/bob/lib.py.bak
echo lib.py > ws/bob/.mochi/reads
run $M land alice; code 0
run $M land bob; code 3; has "$out" "conflicted: lib.py"
run $M conflicts; code 0; has "$out" "F1 conflicted file: lib.py"; has "$out" "L5 flagged"

# the resolver: head workspace with both sides, resolve, land
run $M workspace new res --base head --json; code 0; has "$out" '"conflicted":\["lib.py"\]'
[ -f ws/res/.mochi/conflicts/lib.py.4 ] && [ -f ws/res/.mochi/conflicts/lib.py.5 ] || fail "conflict sides"
grep -q 'return 30' ws/res/.mochi/conflicts/lib.py.5 || fail "side content"
has "$(cat ws/res/.mochi/base)" "^6$"    # based on the change merge-heads landed on both heads
# C31-G11: status on a conflicted base works, names the conflicted file, and is never clean
run $M workspace status res; code 0; has "$out" "conflicted on main: lib.py"; has "$out" "on change 6, 0 changed"
run $M workspace status res --json; code 0; has "$out" '"clean":false'; has "$out" '"base_conflicted":\["lib.py"\]'
run $M workspace new res2 --base head; code 0; has "$out" "lib.py is conflicted on main: this workspace has its first side only"
run $M workspace rm res2; code 1; has "$(cat "$T/command.err")" "conflicted on main lib.py"
[ -f ws/res2/lib.py ] || fail "refused rm removed a conflicted-base workspace"
run $M workspace rm res2 --discard-unlanded; code 0
# main moves while the resolver works: the resolver still lands (never refused)
echo z > ws/alice/z.txt; run $M land alice; code 0
run $M resolve F9 --workspace res; code 1
printf 'def a():\n    return 10\n\n\ndef b():\n    return 50\n' > ws/res/lib.py
printf 'lib.py\nmain.py\n' > ws/res/.mochi/reads
run $M resolve F1 L3 L5 --workspace res --json; code 0
has "$out" '"resolved":\["F1","L3","L5"\]'; has "$out" '"open":\[\]'
run $M conflicts --all; code 0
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

if [ "${MOCHI_TEST_EXPORT:-1}" = 1 ]; then
# mogi export: main as a git commit, checked by reading it back
git init -q g
run $G export g --json; code 0; has "$out" '"ok":true'; has "$out" '"branch":"mochi-main"'
[ "$(git -C g show mochi-main:lib.py | tail -1)" = "# r" ] || fail "exported lib.py"
[ "$(git -C g ls-tree -r --name-only mochi-main | sort | tr '\n' ' ')" = "d.txt e.txt lib.py main.py z.txt " ] || fail "exported files"
run $G export g --branch final; code 0
run $G export g --branch ../x; code 2

else
  echo "Mochi-only workflow: export fixture skipped (MOCHI_TEST_EXPORT=0)"
fi

# workspace rm
run $M workspace rm alice --json; code 0; [ ! -d ws/alice ] || fail "rm"
run $M workspace rm alice; code 1

# parallel landings: the lock serializes them; every change lands once
for i in 1 2 3 4 5 6 7 8; do run $M workspace new p$i --base 13; code 0; echo "p$i" > ws/p$i/p$i.txt; done
for i in 1 2 3 4 5 6 7 8; do $M land p$i >/dev/null & done; wait
python3 "$HIST_CHECK" count .mochi/log 21 || fail "parallel landings: main history differs"
for i in 1 2 3 4 5 6 7 8; do [ "$($M show p$i.txt)" = "p$i" ] || fail "parallel landing p$i"; done
# merge-heads directly (the checkpointed command path): one change on all eight heads, no edits
run $M merge-heads --agent lead; code 0; has "$out" "change 22 landed"
python3 "$HIST_CHECK" merge .mochi/objects 22 12,14,15,16,17,18,19,20,21 || fail "merge-heads metadata differs"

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
if [ "${MOCHI_TEST_EXPORT:-1}" = 1 ]; then run $G export g; code 1; fi
# C14 P6: sorry obligations as a claimable queue (a fresh repository)
mkdir q && cd q && mkdir src
printf 'namespace Demo\n\ntheorem one : 1 = 1 := by\n  sorry\n\ntheorem two : 2 = 2 := by\n  sorry\n\nend Demo\n' > src/Demo.lean
$M init >/dev/null
mkdir -p .mochi; printf 'gate off\n' > .mochi/textgate   # P6's queue needs sorry text to land (docs/no-sorry-text-gate.md)
$M snapshot src >/dev/null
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
$M init >/dev/null
mkdir -p .mochi; printf 'gate off\n' > .mochi/textgate   # P6's queue needs sorry text to land (docs/no-sorry-text-gate.md)
$M snapshot src >/dev/null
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
run $M conflicts; code 0; has "$out" "conflicted file: D.lean"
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
# a stale landing flagged on a file that a later resolve re-created (E1 pilot,
# arm C): reading the file now at the flagged path resolves it
mkdir -p "$T/dk/src" && cd "$T/dk"
printf 'a\nb\n' > src/F.txt
run $M init; run $M snapshot --agent setup src
for w in a b c; do run $M workspace new $w --base 1; code 0; done
printf 'a1\nb\n' > ws/a/F.txt; run $M land a; code 0
printf 'a2\nb\n' > ws/b/F.txt; echo F.txt > ws/b/.mochi/reads; run $M land b; code 3
run $M workspace new r --base head; code 0                                  # on 2 and 3, not 5
printf 'a3\nb\n' > ws/c/F.txt; echo F.txt > ws/c/.mochi/reads; run $M land c; code 3   # 5
F=$($M conflicts --json | python3 -c "import json,sys; print([i['id'] for i in json.load(sys.stdin)['items'] if i['kind']=='file'][0])")
printf 'a12\nb\n' > ws/r/F.txt; echo F.txt > ws/r/.mochi/reads
# The front end refuses the incomplete resolution and changes nothing.
before=$(store_sum)
run $M resolve "$F" L3 --workspace r --json; code 5; has "$out" '"committed":false'
[ "$before" = "$(store_sum)" ] || fail "failed resolve committed"
# Construct historical change 6 explicitly to retain dropped-edit detection.
core_fixture r "resolve $F L3" F.txt
run $M conflicts --json; code 0; has "$out" '"kind":"dropped"'; has "$out" '"changes":\[5\]'
run $M conflicts; code 0; has "$out" "$F dropped edits: F.txt"; has "$out" "+ a3"
run $M workspace new s --base head; code 0
printf 'a123\nb\n' > ws/s/F.txt
# Resolving a subset is atomic: even the closable L6 stays uncommitted.
before=$(store_sum)
run $M resolve L5 L6 --workspace s --json; code 5; has "$out" '"committed":false'
[ "$before" = "$(store_sum)" ] || fail "partial resolve committed"
echo F.txt > ws/s/.mochi/reads
run $M resolve L5 --workspace s --json; code 5; has "$out" '"committed":false'
[ "$before" = "$(store_sum)" ] || fail "still-open resolve committed"
run $M conflicts; has "$out" "  open on: stale, $F (name each F id with L5 in one mochi resolve)"
run $M resolve "$F" L5 L6 --workspace s --json; code 0; has "$out" '"resolved":\["'"$F"'","L5","L6"\]'
run $M conflicts; code 0      # s saw 5 and named F: the dropped edits are decided
# the re-created file's old inode stays conflicted but is not in main's tree:
# main has no conflicts (Repo.mem_conflicts, conflicts_nil)
run $M forge conflicts; code 0; has "$out" '"conflicts":\[\]'
cd ..
# two agents fix the same conflict at once on different bases (E1 run r3): the first fix
# drops the edits of a landing it had not seen; they are listed as dropped (with their
# lines), not lost; the second fix makes a second file at the path, a tree conflict that
# is listed; a workspace on that main works and a resolve repairs it (Agent/Dropped.lean)
mkdir -p "$T/r3/src" && cd "$T/r3"
printf 'import x\n\ndef a():\n    return 1\n\ndef z():\n    return 26\n' > src/o.py
run $M init; run $M snapshot --agent human src
for w in a1 a2 a3; do run $M workspace new $w --base 1; code 0; done
printf 'import x\n\ndef a():\n    return 1\n\ndef one():\n    return 1\n\ndef z():\n    return 26\n' > ws/a1/o.py; run $M land a1; code 0
printf 'import x\n\ndef a():\n    return 1\n\ndef two():\n    return 2\n\ndef z():\n    return 26\n' > ws/a2/o.py; run $M land a2; code 3
run $M workspace new a2fix --base head; code 0
printf 'import x\n\ndef a():\n    return 1\n\ndef three():\n    return 3\n\ndef z():\n    return 26\n' > ws/a3/o.py; run $M land a3; code 3
run $M workspace new a3fix --base head; code 0
printf 'import x\n\ndef a():\n    return 1\n\ndef one():\n    return 1\n\ndef two():\n    return 2\n\ndef z():\n    return 26\n' > ws/a2fix/o.py
run $M land a2fix --json; code 1; has "$out" "landing refused: your base has conflicts"     # a plain land settles nothing
before=$(store_sum)
run $M resolve F1 L3 --workspace a2fix --json; code 5; has "$out" '"committed":false'
[ "$before" = "$(store_sum)" ] || fail "dropped resolve committed"
core_fixture a2fix "resolve F1 L3" o.py
run $M conflicts --json; code 0; has "$out" '"kind":"dropped"'; has "$out" 'def three'
r3_all() { printf 'import x\n\ndef a():\n    return 1\n\ndef one():\n    return 1\n\ndef two():\n    return 2\n\ndef three():\n    return 3\n\ndef z():\n    return 26\n'; }
r3_all > ws/a3fix/o.py
before=$(store_sum)
run $M resolve F1 L5 --workspace a3fix --json; code 3; has "$out" '"committed":false'
[ "$before" = "$(store_sum)" ] || fail "tree-conflicting resolve committed"
core_fixture a3fix "resolve F1 L5" o.py
run $M conflicts --json; code 0; has "$out" '"kind":"tree"'
run $M workspace new fresh --base head; code 0
ls ws/fresh | grep -q '^o.py~F' || fail "no second entry for the tree conflict"
r3_all > ws/fresh/o.py; for f in ws/fresh/o.py~F*; do rm -- "$f"; done
ids=$($M conflicts --json | python3 -c 'import json,sys; print(" ".join(json.load(sys.stdin)["open"]))')
# The dirty tree cannot map the stale-key rereads yet. The all-ID request is
# atomic; repair the file/tree IDs first, then reread from the clean base.
before=$(store_sum)
run $M resolve $ids --workspace fresh --json; code 5; has "$out" '"committed":false'
[ "$before" = "$(store_sum)" ] || fail "tree/stale partial resolve committed"
fids=$($M conflicts --json | python3 -c 'import json,sys; print(" ".join(x for x in json.load(sys.stdin)["open"] if x.startswith("F")))')
run $M resolve $fids --workspace fresh; code 0
run $M refresh fresh; code 0
lids=$($M conflicts --json | python3 -c 'import json,sys; print(" ".join(x for x in json.load(sys.stdin)["open"] if x.startswith("L")))')
run $M resolve $lids --workspace fresh; code 0
run $M conflicts; code 0
run $M show o.py; has "$out" 'def one'; has "$out" 'def two'; has "$out" 'def three'
cd ..
# A tree conflict leaves main with no single flattening, so no path has content:
# `show` must fail and say so, not print it where a caller reads the file's
# bytes. The shape is 699's, the incident that blocked the fleet: a workspace
# that never refreshed is handed a file by a byte copy from a newer one, so it
# creates a second inode at a path main already has -- and ONE such conflict
# makes EVERY path on main unreadable, which is the damage worth a loud exit.
mkdir -p "$T/tc/src" && cd "$T/tc"
printf 'base\n' > src/a.txt
run $M init; run $M snapshot --agent setup src
for w in a b; do run $M workspace new $w --base 1; code 0; done
printf 'hello\n' > ws/a/x.txt; run $M land a; code 0
printf 'hello\n' > ws/b/x.txt # independently add the same path from an old base
run $M land b; code 3; has "$out" "conflicted: (the directory tree)"
run $M conflicts; code 0; has "$out" "tree conflict: x.txt"
# 699's signature: two entries at the one path (ids are inodes, so count them)
[ "$(printf '%s\n' "$out" | grep -c 'tree conflict: x.txt')" = 2 ] ||
  fail "expected two entries at x.txt: $out"
# an unrelated path, the blast radius: the failure is loud and stdout stays empty
run $M show a.txt; code 1
[ -z "$out" ] || fail "show wrote '$out' to stdout for a main with no flattening"
e=$($M show a.txt 2>&1 >/dev/null) || true   # it exits 1 now, which is the point
case "$e" in *"CONFLICT in the tree"*) ;; *) fail "show did not say why on stderr: $e" ;; esac
run $M show; code 1           # the file listing cannot be answered either
# and neither can the forge's reads: every query read off main's flattened tree
# fails and says why, instead of answering null, [] or "noFile" as a readable
# main would (C27-R-forge-files-null; Fast.serveStE)
for fq in files conflicts tree histories raws bundle; do
  run $M forge $fq; code 1
  [ -z "$out" ] || fail "forge $fq wrote '$out' to stdout for a main with no flattening"
done
run $M forge blame a.txt; code 1   # not "noFile" for a path that IS on main
run $M forge raw a.txt; code 1
run $M forge history a.txt; code 1
run $M forge search base; code 1
e=$($M forge files 2>&1 >/dev/null) || true
case "$e" in *"no flattening"*) ;; *) fail "forge files did not say why on stderr: $e" ;; esac
# the two queries that do not read the tree still answer (serveStE is serveSt there)
run $M forge changes; code 0; has "$out" '"changes":'
run $M forge change 1; code 0; has "$out" '"change":1'
# and it is recoverable: keep one entry, resolve, main reads again
run $M workspace new fix --base head; code 0
ls ws/fix | grep -q '^x.txt~F' || fail "no second entry for the tree conflict"
for f in ws/fix/x.txt~F*; do rm -- "$f"; done
ids=$($M conflicts --json | python3 -c 'import json,sys; print(" ".join(json.load(sys.stdin)["open"]))')
run $M resolve $ids --workspace fix; code 0
run $M conflicts; code 0
run $M show a.txt; code 0; has "$out" "base"
run $M show x.txt; code 0; has "$out" "hello"
# the forge answers again, and an empty conflicts list means what it says: this
# main is readable and has no conflicted file, which is the answer the test
# above (`forge conflicts` after a re-created inode, Repo.mem_conflicts and
# conflicts_nil) relies on and which the guard must not have taken away
run $M forge files; code 0; has "$out" '"files":\['
run $M forge conflicts; code 0; has "$out" '"conflicts":\[\]'
cd ..
echo "tree conflict: main unreadable, said loudly, recoverable: ok"

# C27-R-land-on-conflicted-base, option D: the move the refusal already asks for
# ("move your work to a workspace on a main without them"), done by the client
# instead of by hand. 604 and 618 did it by hand with a file copy, and 699 is
# what that costs when the copy and the base marker disagree: fifteen paths
# already on main were submitted as new files and main stopped flattening.
# `--from` carries exactly what `workspace status` reports, into a checkout the
# server based itself, so the landing is the ordinary snapshot against the base
# it names, and the conflict is left alone.
mkdir -p "$T/mv/src" && cd "$T/mv"
printf 'base\n' > src/keep.txt; printf 'a\nb\n' > src/f.txt; printf 'bye\n' > src/gone.txt
run $M init; run $M snapshot --agent setup src
for w in a b; do run $M workspace new $w --base 1; code 0; done
printf 'a1\nb\n' > ws/a/f.txt; run $M land a; code 0
printf 'a2\nb\n' > ws/b/f.txt; run $M land b; code 3
run $M conflicts; code 0; has "$out" "conflicted file: f.txt"
# the agent's work, on a base that already carries the conflict
run $M workspace new mine --base head; code 0
printf 'MY EDIT\n' > ws/mine/keep.txt
printf 'my new file\n' > ws/mine/added.txt
rm ws/mine/gone.txt
# C27-R-land-on-conflicted-base, option A: `mine` writes none of the conflict's paths, so the
# overlap-only gate lets it land now; what is still refused here is a landing that does write the
# conflicted path, and that is the case option D's move is for.
run $M workspace new touch --base head; code 0
printf 'MINE\nb\n' > ws/touch/f.txt
run $M land touch --json; code 1; has "$out" "landing refused: your base has conflicts"
has "$out" "f.txt"
# the move: one command, nothing copied by hand
run $M workspace new fresh --base 1 --from mine; code 0
has "$out" "carried 2 changed or added and 1 removed path(s) from mine into fresh"
# nothing dropped: every kind of edit arrived
[ "$(cat ws/fresh/keep.txt)" = "MY EDIT" ] || fail "the move dropped the edit to keep.txt"
[ "$(cat ws/fresh/added.txt)" = "my new file" ] || fail "the move dropped the added file"
[ ! -e ws/fresh/gone.txt ] || fail "the move did not carry the removal of gone.txt"
[ "$(cat ws/fresh/f.txt)" = "a
b" ] || fail "the move carried something it should not have: f.txt is not the agent's edit"
run $M land fresh; code 0
[ "$($M show keep.txt)" = "MY EDIT" ] || fail "keep.txt did not land"
[ "$($M show added.txt)" = "my new file" ] || fail "added.txt did not land"
run $M show gone.txt; code 1                      # the removal landed
# and the conflict is exactly where it was: open, untouched, both sides
run $M conflicts; code 0; has "$out" "conflicted file: f.txt"
cd ..
echo "move to a clean base: every edit carried, nothing else, the conflict untouched: ok"

# self-contained reports and `mochi refresh` (a fresh repository)
mkdir -p "$T/rf/src" && cd "$T/rf"
printf 'def a():\n    return 1\n\n\ndef b():\n    return 2\n' > src/lib.py
printf 'from lib import a\nprint(a())\n' > src/main.py; printf 'z\n' > src/z.txt
run $M init; run $M snapshot --agent setup src
for w in a b c d e f; do run $M workspace new $w --base 1; code 0; done
sed -i.bak 's/return 1/return 10/' ws/a/lib.py; rm ws/a/z.txt; rm -f ws/a/*.bak
run $M land a; code 0                                                                  # 2
echo lib.py > ws/b/.mochi/reads; printf 'from lib import a\nprint(a() + 1)\n' > ws/b/main.py
run $M land b --json; code 3                                                           # 3: stale, no conflict
has "$out" '"changed":\[{"path":"lib.py","diff":"@@ -1 +1 @@\\u000a def a():\\u000a-    return 1\\u000a+    return 10'
has "$out" '"sides":\[\]'
# refresh after the stale flag: on the head, its landed edit kept, the read file's hunks listed
run $M refresh b --json; code 0
has "$out" '"from":3'; has "$out" '"open":\["L3"\]'; has "$out" '"changed":\[{"path":"lib.py"'
grep -q 'return 10' ws/b/lib.py || fail "refresh did not bring main's lib.py"
grep -q 'a() + 1' ws/b/main.py || fail "refresh lost the workspace's edit"
[ ! -e ws/b/z.txt ] || fail "refresh kept a file main removed"
echo lib.py > ws/b/.mochi/reads
run $M resolve L3 --workspace b --json; code 0; has "$out" '"resolved":\["L3"\]'
# a pending read that main changed: refused, workspace untouched
echo lib.py > ws/c/.mochi/reads
run $M refresh c --json; code 1; has "$out" 'land first'
grep -q 'return 1$' ws/c/lib.py || fail "a refused refresh changed the workspace"
# unlanded edits are kept and land cleanly afterwards
sed -i.bak 's/return 2/return 20/' ws/d/lib.py; rm ws/d/lib.py.bak
run $M refresh d; code 0; has "$out" "moved from change 1 to change"
grep -q 'return 20' ws/d/lib.py && grep -q 'return 10' ws/d/lib.py && grep -q 'a() + 1' ws/d/main.py || fail "refresh merge"
run $M land d --json; code 0; has "$out" '"flags":\["clean"\]'
[ "$($M show lib.py | tail -1)" = "    return 20" ] || fail "refreshed landing content"
[ "$($M show lib.py | sed -n 2p)" = "    return 10" ] || fail "refreshed landing kept main's edit"
# an edit that conflicts with main: refused with both sides, workspace untouched
sed -i.bak 's/return 1/return 99/' ws/e/lib.py; rm ws/e/lib.py.bak
run $M refresh e --json; code 3; has "$out" '"conflicts":\["lib.py"\]'; has "$out" '"sides":\[{"path":"lib.py"'
grep -q 'return 99' ws/e/lib.py || fail "a refused refresh changed the workspace"
# several heads: refresh runs merge-heads first, as workspace new --base head
run $M workspace new g --base 1; echo y > ws/g/y.txt; run $M land g; code 0
echo w > ws/f/w.txt; run $M land f; code 0
run $M workspace new h --base 1; echo q > ws/h/q.txt; run $M land h; code 0
run $M refresh f --json; code 0
[ -f ws/f/y.txt ] && [ -f ws/f/q.txt ] && [ -f ws/f/w.txt ] || fail "refresh onto merged heads"
grep -q '"event":"refresh","workspace":"b"' .mochi/events.jsonl || fail "refresh event"
# main with an open conflict that is not the workspace's: a workspace with edits is refused,
# exit 4, untouched (refuseOpen, refresh_open: on main its edits could not land until the
# conflict is resolved); one with no edits moves onto that main (viewFilesAny), and a plain
# land from there is refused (it would settle the conflict without deciding)
for w in p q r ne; do run $M workspace new $w --base head; code 0; done
printf 'from lib import a\nprint(a(), "p")\n' > ws/p/main.py; run $M land p; code 0
printf 'from lib import a\nprint(a(), "q")\n' > ws/q/main.py; run $M land q --json; code 3
has "$out" '"conflicts":\["main.py"\]'
F=$($M conflicts --json | python3 -c 'import json,sys; print([i["id"] for i in json.load(sys.stdin)["items"] if i["id"].startswith("F")][0])')
echo r > ws/r/r.txt
cp -R ws/r r.before
set +e; err=$($M refresh r 2>&1 >/dev/null); rc=$?; set -e; code 4
has "$err" "refresh refused: main has open conflicts that are not from your edits ($F main.py)"
has "$err" "your workspace is unchanged"
run $M refresh r --json; code 4
has "$out" '"ok":false'; has "$out" "\"conflicts\":\[{\"id\":\"$F\",\"path\":\"main.py\"}\]"; has "$out" '"exit":4'
diff -r r.before ws/r >/dev/null || fail "a refused refresh changed the workspace"
grep -q '"event":"refresh","workspace":"r"' .mochi/events.jsonl && fail "a refused refresh logged an event"
run $M refresh ne --json; code 0; has "$out" '"conflicted":\["main.py"\]'
# C27-R-land-on-conflicted-base, option A: a landing from that main whose paths do not overlap
# the conflict's lands, and the conflict stays open and byte-identical -- the snapshot leaves a
# conflicted file the workspace still holds as the base's first side alone (`leftAlone`,
# `snapshotU`), and the gate refuses only what the landing writes (`undecidedOn`).
run $M workspace new ok1 --base head; code 0
echo ok1 > ws/ok1/ok1.txt; run $M land ok1 --json; code 0; has "$out" '"flags":\["clean"\]'
[ "$($M show ok1.txt)" = "ok1" ] || fail "the landing from a conflicted base did not land its own file"
set +e; err=$($M show main.py 2>&1 >/dev/null); rc=$?; set -e; code 1; has "$err" "is conflicted"
run $M conflicts --json; code 0
has "$out" "\"id\":\"$F\""; has "$out" '"path":"main.py"'; has "$out" '"open":true'
# both sides are still there, byte for byte, as a fresh checkout writes them
run $M workspace new chk --base head; code 0
[ "$(ls ws/chk/.mochi/conflicts | wc -l)" -eq 2 ] || fail "expected both sides of main.py on disk"
grep -q 'print(a(), "p")' ws/chk/.mochi/conflicts/* || fail "the first side changed"
grep -q 'print(a(), "q")' ws/chk/.mochi/conflicts/* || fail "the second side changed"
# and the 699 shape still refuses: a landing that does write the conflicted path
printf 'from lib import a\nprint(a(), "ne")\n' > ws/ne/main.py
run $M land ne --json; code 1; has "$out" "landing refused: your base has conflicts"
has "$out" "$F main.py"
run $M refresh ne --json; code 1; has "$out" "refresh refused: main still has conflicts"
has "$out" "$F main.py"; has "$out" "mochi resolve"
grep -q '"ne"' ws/ne/main.py || fail "refresh changed the edited conflict side"
run $M workspace new fix --base head; code 0
printf 'from lib import a\nprint(a(), "pq")\n' > ws/fix/main.py
run $M resolve $F --workspace fix; code 0
run $M refresh r --json; code 0
grep -q '"pq"' ws/r/main.py && [ -f ws/r/r.txt ] || fail "refresh after the conflict was resolved"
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
  # The text gate refuses a placeholder before any store or base change.
  $LF . write >/dev/null 2>&1
  run $M workspace new p2 --base 2; code 0
  printf 'namespace G\n\ntheorem key (n : Nat) : 0 + n = n := Nat.zero_add n\n\ntheorem two : 2 = 2 := by sorry\n\nend G\n' > ws/p2/G.lean
  $LF . write p2 >/dev/null 2>&1
  cp .mochi/log p2-log.before
  cp .mochi/objects p2-objects.before
  cp ws/p2/.mochi/base p2-base.before
  run $M land p2 --json; code 1
  has "$out" 'Lean text gate'
  cmp -s .mochi/log p2-log.before || fail "text refusal changed the log"
  cmp -s .mochi/objects p2-objects.before || fail "text refusal changed objects"
  cmp -s ws/p2/.mochi/base p2-base.before || fail "text refusal changed the base"
  # C17 P2/P3 remain separate: this temporary malicious candidate replaces
  # a theorem with an explicit axiom, exercising semantic facts and loss.
  printf 'namespace G\n\ntheorem key (n : Nat) : 0 + n = n := Nat.zero_add n\n\naxiom two : 2 = 2\n\nend G\n' > ws/p2/G.lean
  $LF . write p2 >/dev/null 2>&1
  run $M land p2 --json; code 3
  has "$out" '"new_axioms":\[{"decl":"G.two","axiom":"G.two"}\]'
  has "$out" '"theorems_lost":\["G.two"\]'
  # an unrelated change passes
  $LF . write >/dev/null 2>&1
  run $M workspace new p3 --base 3; code 0
  printf 'namespace G\n\ntheorem key (n : Nat) : 0 + n = n := Nat.zero_add n\n\naxiom two : 2 = 2\n\ntheorem three : 3 = 3 := rfl\n\nend G\n' > ws/p3/G.lean
  $LF . write p3 >/dev/null 2>&1
  run $M land p3 --json; code 0; has "$out" '"ok":true'
  has "$out" '"gate":{"how":"exact","ok":true'
  # an approval lets a pinned statement change
  printf 'pin G.key\napprove G.key\n' > .mochi/pinned
  $LF . write >/dev/null 2>&1
  run $M workspace new p4 --base 4; code 0
  printf 'namespace G\n\ntheorem key (n : Nat) : n + 0 = n := Nat.add_zero n\n\naxiom two : 2 = 2\n\ntheorem three : 3 = 3 := rfl\n\nend G\n' > ws/p4/G.lean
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

# C15b: build-graph read sets. C imports B imports A (WS/.mochi/imports, as
# tools/lake_imports.py writes it). A change that edits only C, never opening
# A, is stale when A changed on main; without the graph it is not.
mkdir c15b && cd c15b
mkdir -p src/pkg
printf 'def a := 1\n' > src/pkg/A.lean
printf 'import A\ndef b := a\n' > src/pkg/B.lean
printf 'import B\ndef c := b\n' > src/pkg/C.lean
printf 'leanprover/lean4:v4.34.1\n' > src/pkg/lean-toolchain
$M init >/dev/null; $M snapshot --agent setup src >/dev/null
GRAPH='pkg/A.lean\tpkg/lean-toolchain\npkg/B.lean\tpkg/A.lean\tpkg/lean-toolchain\npkg/C.lean\tpkg/B.lean\tpkg/lean-toolchain\n'
for w in x y z u v; do run $M workspace new $w --base 1; code 0; done
printf 'def a := 2\n' > ws/x/pkg/A.lean
run $M land x --json; code 0; has "$out" '"build_reads":\[\]'
printf 'import B\ndef c := b + 1\n' > ws/y/pkg/C.lean; printf "$GRAPH" > ws/y/.mochi/imports
run $M land y --json; code 3; has "$out" '"flags":\["stale"\]'
has "$out" '"paths":\["pkg/A.lean"\]'
has "$out" '"build_reads":\["pkg/C.lean"'   # the edited root comes first
set_is "$out" build_reads "pkg/A.lean pkg/B.lean pkg/C.lean pkg/lean-toolchain"
# a module importing A without naming anything of it (an instance, a simp set,
# notation): C14's declaration reads see nothing, and without the graph
# nothing is read, so nothing is stale
printf 'import A\ndef d := 3\n' > ws/z/pkg/D.lean
run $M land z --json; code 0; has "$out" '"build_reads":\[\]'; has "$out" '"decl_stale":\[\]'
# a toolchain bump makes every in-flight Lean change stale
printf 'leanprover/lean4:v4.35.0\n' > ws/u/pkg/lean-toolchain; run $M land u; code 0
printf 'import A\ndef b := a + 1\n' > ws/v/pkg/B.lean; printf "$GRAPH" > ws/v/.mochi/imports
run $M land v --json; code 3; has "$out" '"workspace":"u","paths":\["pkg/lean-toolchain"\]'
run $M land v; code 0  # nothing new on main since: clean again
cd ..
# without .mochi/imports, a Lake package's graph is read from the headers (HeaderGraph):
# no tool run needed; a .mochi/imports with no edges turns it off
mkdir c15h && cd c15h
mkdir -p src/pkg/P
printf 'import Lake\nopen Lake DSL\npackage pkg\nlean_lib P\n' > src/pkg/lakefile.lean
printf 'leanprover/lean4:v4.34.1\n' > src/pkg/lean-toolchain
printf 'def a := 1\n' > src/pkg/P/A.lean
printf 'import P.A\ndef b := a\n' > src/pkg/P/B.lean
printf 'module\n\npublic import P.B\ndef c := b\n' > src/pkg/P/C.lean
$M init >/dev/null; $M snapshot --agent setup src >/dev/null
for w in x y z; do run $M workspace new $w --base 1; code 0; done
printf 'def a := 2\n' > ws/x/pkg/P/A.lean
run $M land x; code 0
printf 'module\n\npublic import P.B\ndef c := b + 1\n' > ws/y/pkg/P/C.lean
run $M land y --json; code 3; has "$out" '"flags":\["stale"\]'; has "$out" '"paths":\["pkg/P/A.lean"\]'
has "$out" '"build_reads":\["pkg/P/C.lean"'
set_is "$out" build_reads "pkg/P/A.lean pkg/P/B.lean pkg/P/C.lean pkg/lean-toolchain"
has "$out" '"stale_via":\[{"path":"pkg/P/A.lean","via":\["pkg/P/C.lean","pkg/P/B.lean","pkg/P/A.lean"\]}\]'
#   the text report names the import chain (C15b-D1)
printf 'module\n\npublic import P.B\ndef c := b + 2\n' > ws/y/pkg/P/C.lean
run $M workspace new y2 --base 1; code 0; printf 'module\n\npublic import P.B\ndef c := b + 2\n' > ws/y2/pkg/P/C.lean
run $M land y2; code 3; has "$out" 'stale through imports: pkg/P/C.lean → pkg/P/B.lean → pkg/P/A.lean'
printf 'import P.A\ndef d := 4\n' > ws/z/pkg/P/D.lean; printf 'off\n' > ws/z/.mochi/imports
run $M land z --json; code 0; has "$out" '"build_reads":\["pkg/P/D.lean"\]'
cd ..
echo "C15b build-graph reads: ok"

echo "agent workflow: ok"
