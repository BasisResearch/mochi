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
run $M resolve F9 --workspace res; code 1
printf 'def a():\n    return 10\n\n\ndef b():\n    return 50\n' > ws/res/lib.py
printf 'lib.py\nmain.py\n' > ws/res/.mochi/reads
run $M resolve F1 L3 L5 --workspace res --json; code 0
has "$out" '"resolved":\["F1","L3","L5"\]'; has "$out" '"open":\[\]'
run $M conflicts; code 0
has "$out" "L3 flagged: change 3 (by bob): stale; resolved by change 6"
[ "$($M show lib.py | tail -1)" = "    return 50" ] || fail "resolved content"

# a head workspace lands even if main moved meanwhile (it is based on a merge change)
run $M workspace new carol --base 6; code 0
run $M workspace new dave --base 6; code 0
echo '# c' >> ws/carol/main.py; run $M land carol; code 0
echo '# d' > ws/dave/d.txt; run $M land dave; code 0
run $M workspace new res2 --base head --json; code 0; has "$out" '"base":9'
echo '# e' > ws/carol/e.txt; run $M land carol; code 0
echo '# r' >> ws/res2/lib.py; run $M land res2; code 0
[ "$($M show main.py | tail -1)" = "# c" ] || fail "res2 undid carol's change"
[ "$($M show lib.py | tail -1)" = "# r" ] || fail "res2's change"

# mogi export: main as a git commit, checked by reading it back
git init -q g
run $G export g --json; code 0; has "$out" '"ok":true'; has "$out" '"branch":"mochi-main"'
[ "$(git -C g show mochi-main:lib.py | tail -1)" = "# r" ] || fail "exported lib.py"
[ "$(git -C g ls-tree -r --name-only mochi-main | sort | tr '\n' ' ')" = "d.txt e.txt lib.py main.py " ] || fail "exported files"
run $G export g --branch final; code 0
run $G export g --branch ../x; code 2

# workspace rm
run $M workspace rm alice --json; code 0; [ ! -d ws/alice ] || fail "rm"
run $M workspace rm alice; code 1

# parallel landings: the lock serializes them; every change lands once
for i in 1 2 3 4 5 6 7 8; do run $M workspace new p$i --base 11; code 0; echo "p$i" > ws/p$i/p$i.txt; done
for i in 1 2 3 4 5 6 7 8; do $M land p$i >/dev/null & done; wait
n=$($M log | wc -l | tr -d ' '); [ "$n" = 19 ] || fail "parallel landings: $n changes on main"
for i in 1 2 3 4 5 6 7 8; do [ "$($M show p$i.txt)" = "p$i" ] || fail "parallel landing p$i"; done

# the event log: one JSON object per line, with the kinds and workspaces
E=.mochi/events.jsonl
[ "$(grep -c '"event":"land"' $E)" = 17 ] || fail "land events"
grep -q '"event":"flag","workspace":"bob","change":3,"flag":"stale"' $E || fail "flag event"
grep -q '"event":"conflict","workspace":"bob","change":5,"path":"lib.py"' $E || fail "conflict event"
grep -q '"event":"resolve","workspace":"res","change":6,"ids":\["F1","L3","L5"\],"resolved":\["F1","L3","L5"\]' $E || fail "resolve event"
grep -q '"event":"workspace_rm","workspace":"alice"' $E || fail "rm event"
if command -v python3 >/dev/null; then
  python3 -c "import json,sys; [json.loads(l) for l in open('$E')]" || fail "event log is not JSONL"
fi
# exporting a conflicted main is refused
run $M workspace new y1 --base 19; code 0; run $M workspace new y2 --base 19; code 0
echo y1 > ws/y1/yy.txt; echo y2 > ws/y2/yy.txt
run $M land y1; code 0; run $M land y2; code 3
run $G export g; code 1
echo "agent workflow: ok"
