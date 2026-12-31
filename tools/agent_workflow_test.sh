#!/bin/sh
# End-to-end check of the agent workflow (C13; docs/c13-spec.md parts 2 and 4) through
# checked landings: workspaces from a base, `mochi land` with captured read sets, private
# refusals, `mochi refresh`, `mochi conflicts`, `mochi resolve`, `workspace rm`, --json
# output and exit codes, the event log, and competing landings.
# Main has one head and no conflicts. Work that does not extend it stays in its workspace
# and in a private proposal, and no refusal writes to the store.
# Usage: [MOCHI_TEST_EXPORT=0] tools/agent_workflow_test.sh   (needs python3)
#   after `lake build mochi mochid mogi` (mogi is used for the git export).
. "$(dirname "$0")/fuzz/checked_store.sh"
set -e
command -v python3 >/dev/null 2>&1 || { echo "FAIL: python3 is not on PATH, and this suite needs it (see C27-R-daemon-crash-flake); a suite that cannot run has NOT passed" >&2; exit 1; }
TOOLS=$(cd "$(dirname "$0")" && pwd); B=$(cd "$TOOLS/../spec" && pwd)/.lake/build/bin; M=$B/mochi; G=$B/mogi
HIST_CHECK=$TOOLS/remote/store_history_check.py
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
# Sections share no store, so they run at the same time, each with its own scratch files.
W=$T; parts=
part() { W=$T/$1.part; mkdir "$W"; ( set -e; "$1" ) > "$W/log" 2>&1 & parts="$parts $1:$!"; W=$T; }
finish() {
  bad=0
  for p in $parts; do
    if wait "${p#*:}"; then cat "$T/${p%%:*}.part/log"; else echo "FAIL: ${p%%:*}"; tail -20 "$T/${p%%:*}.part/log"; bad=1; fi
  done
  [ "$bad" = 0 ] || exit 1
}
# run a command, capture stdout in $out, stderr in $err and the exit code in $rc
run() { set +e; out=$("$@" 2>"$W/command.err"); rc=$?; set -e; err=$(cat "$W/command.err"); }
code() { [ "$rc" = "$1" ] || fail "exit $rc, expected $1: $out $err"; }
store_sum() { sha256sum .mochi/objects .mochi/log .mochi/events.jsonl; }
# land WS and require a clean landing
lands() { run $M land --json "$@"; code 0; has "$out" '"flags":\["clean"\]'; has "$out" '"committed":true'; }
# land WS (whose edit is FILE) and require a private refusal that writes nothing
refused() {
  r_ws=$1 r_file=$2; shift 2; r_before=$(store_sum)
  stale_proposal "$M" . "$r_ws" "$r_file" "$@" || fail "$r_ws was not refused privately"
  [ "$r_before" = "$(store_sum)" ] || fail "refusing $r_ws wrote to the store"
  run $M conflicts --json; code 0; has "$out" '"items":\[\],"open":\[\]'
}
# refresh WS onto main's head and require its edits to merge
refreshes() { run $M refresh "$1" --json; code 0; has "$out" '"conflicted":\[\]'; }
# refresh WS and require a refusal over PATH that changes neither the workspace nor the store
overlaps() {
  o_store=$(store_sum); rm -rf "$W/ws.before"; cp -R "ws/$1" "$W/ws.before"
  run $M refresh "$1" --json; code 3
  has "$out" '"ok":false'; has "$out" "\"conflicts\":\[\"$2\"\]"
  diff -r "$W/ws.before" "ws/$1" >/dev/null || fail "a refused refresh changed $1"
  [ "$o_store" = "$(store_sum)" ] || fail "a refused refresh wrote to the store"
}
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

# One checked genesis holds every section's files. Each section starts from its own copy.
mkdir -p seed src/d src/pkg/P src/decl
printf 'def a():\n    return 1\n\n\ndef b():\n    return 2\n' > src/lib.py
printf 'from lib import a\nprint(a())\n' > src/main.py
printf 'z\n' > src/gone.txt; printf 'base\n' > src/keep.txt
printf 'a\nb\n' > src/d/F.txt; printf 'x\n' > src/G.txt
printf 'import x\n\ndef a():\n    return 1\n\ndef z():\n    return 26\n' > src/o.py
printf 'namespace D\n\ndef foo : Nat := 1\n\ntheorem t : foo = 1 := by\n  rfl\n\ntheorem u : 2 = 2 := by\n  rfl\n\nend D\n' > src/decl/D.lean
printf 'import Lake\nopen Lake DSL\npackage pkg\nlean_lib P\n' > src/pkg/lakefile.lean
printf 'leanprover/lean4:v4.34.1\n' > src/pkg/lean-toolchain
printf 'def a := 1\n' > src/pkg/P/A.lean
printf 'import P.A\ndef b := a\n' > src/pkg/P/B.lean
printf 'module\n\npublic import P.B\ndef c := b\n' > src/pkg/P/C.lean
checked_store "$M" seed src || fail "genesis"
section() { mkdir "$T/$1"; cp -R "$T/seed/.mochi" "$T/$1/"; cd "$T/$1"; }
workspaces() { for w in "$@"; do run $M workspace new "$w" --base head; code 0; done; }

core() {
section core
run $M workspace new alice --base 1 --json; code 0
has "$out" '"ok":true'; has "$out" '"path":"ws/alice"'; has "$out" '"base":1'
run $M workspace new bob --base 1; code 0
[ "$(cat ws/alice/.mochi/base)" = 1 ] || fail "base marker"
cmp -s ws/alice/lib.py ../src/lib.py || fail "checkout content"
before=$(store_sum)
run $M workspace new alice --base 1 --json; code 1; has "$out" '"ok":false'
run $M workspace new x --base 9; code 1
run $M workspace new ../x --base 1; code 1
run $M land src; code 1
run $M frobnicate; code 2
# checked landing is the only way to add a change
for c in "snapshot ../src" merge-heads "merge 1"; do
  run $M $c; code 2; has "$err" "no command ${c%% *}"
done
[ "$before" = "$(store_sum)" ] || fail "a refused command wrote to the store"

# alice changes lib.py; bob read lib.py (captured) and changes main.py: bob is refused, and
# keeps his captured reads, so a retry cannot lose what the first attempt knew
sed -i.bak 's/return 1/return 10/' ws/alice/lib.py; rm ws/alice/lib.py.bak
printf 'lib.py\nmain.py\n' > ws/bob/.mochi/reads; cp ws/bob/.mochi/reads reads.before
printf 'from lib import a\nprint(a() + 1)\n' > ws/bob/main.py
lands alice                                                                            # 2
[ "$(cat ws/alice/.mochi/base)" = 2 ] || fail "base moves to the landed change"
refused bob main.py
cmp reads.before ws/bob/.mochi/reads || fail "a refusal dropped the captured reads"
refused bob main.py --json
# a pending read that main changed: refresh does not move past it either
cp -R ws/bob bob.before; before=$(store_sum)
run $M refresh bob --json; code 1; has "$out" 'you read lib.py, which main has changed'
diff -r bob.before ws/bob || fail "a refused refresh changed the workspace"
[ "$before" = "$(store_sum)" ] || fail "a refused refresh wrote to the store"
# reviewed again on main's head: bob's edit, with the lib.py he now sees
run $M workspace new bob2 --base head --from bob; code 0
has "$out" "carried 1 changed or added and 0 removed path(s) from bob into bob2"
grep -q 'return 10' ws/bob2/lib.py || fail "the review workspace lacks alice's edit"
printf 'lib.py\nmain.py\n' > ws/bob2/.mochi/reads
lands bob2; has "$out" '"reads":\["lib.py","main.py"\]'                                # 3
[ ! -s ws/bob2/.mochi/reads ] || fail "captured reads not cleared by a landing"

# both edit b() on the same base: the second is refused, and refresh shows both sides
run $M refresh alice; code 0
workspaces carol
sed -i.bak 's/return 2/return 20/' ws/alice/lib.py; rm ws/alice/lib.py.bak
sed -i.bak 's/return 2/return 30/' ws/carol/lib.py; rm ws/carol/lib.py.bak
lands alice                                                                            # 4
refused carol lib.py --read lib.py
overlaps carol lib.py; has "$out" '"sides":\[{"path":"lib.py","change":4,"workspace":"alice"'
has "$out" '-    return 30\\u000a+    return 20'
[ "$($M show lib.py | tail -1)" = "    return 20" ] || fail "a refused edit reached main"
# the resolver decides on main's head; main can move while it works
workspaces res dave
run $M workspace status res --json; code 0; has "$out" '"clean":true'; has "$out" '"base_conflicted":\[\]'
echo z > ws/dave/z.txt; lands dave                                                     # 5
printf 'def a():\n    return 10\n\n\ndef b():\n    return 50\n' > ws/res/lib.py
refused res lib.py
# no public item was made for any of this, so resolve has nothing to name and writes nothing
before=$(store_sum); base=$(cat ws/res/.mochi/base)
for ids in F9 "F1 L3 L5"; do
  run $M resolve $ids --workspace res --json; code 1
  has "$out" '"committed":false'; has "$out" '"change":null'; has "$out" 'unknown conflict'
done
[ "$before" = "$(store_sum)" ] && [ "$base" = "$(cat ws/res/.mochi/base)" ] || fail "an unknown resolve wrote"
refreshes res; [ -f ws/res/z.txt ] || fail "refresh did not bring dave's file"
lands res                                                                              # 6
[ "$($M show lib.py | tail -1)" = "    return 50" ] || fail "resolved content"
[ "$($M show main.py | tail -1)" = "print(a() + 1)" ] || fail "res undid bob's change"
[ "$($M show z.txt)" = z ] || fail "res undid dave's change"
run $M conflicts --all; code 0; has "$out" "nothing to resolve"

if [ "${MOCHI_TEST_EXPORT:-1}" = 1 ]; then
# mogi export: main as a git commit, checked by reading it back
git init -q g
run $G export g --json; code 0; has "$out" '"ok":true'; has "$out" '"branch":"mochi-main"'
[ "$(git -C g show mochi-main:lib.py | tail -1)" = "    return 50" ] || fail "exported lib.py"
[ "$(git -C g ls-tree -r --name-only mochi-main | sort)" = "$($M show | sort)" ] || fail "exported files"
run $G export g --branch final; code 0
run $G export g --branch ../x; code 2
else
  echo "Mochi-only workflow: export fixture skipped (MOCHI_TEST_EXPORT=0)"
fi

# workspace rm: refused while it holds unlanded work
run $M workspace rm carol; code 1; has "$err" "unlanded edits"
grep -q 'return 30' ws/carol/lib.py || fail "a refused rm touched the workspace"
run $M workspace rm carol --discard-unlanded; code 0; [ ! -d ws/carol ] || fail "rm --discard-unlanded"
run $M workspace rm alice --json; code 0; [ ! -d ws/alice ] || fail "rm"
run $M workspace rm alice; code 1

# competing landings from one base: exactly one extends main, the others stay private,
# and each lands once after a refresh
workspaces p1 p2 p3 p4 p5 p6
for i in 1 2 3 4 5 6; do echo "p$i" > ws/p$i/p$i.txt; done
for i in 1 2 3 4 5 6; do { $M land p$i > p$i.out 2>&1 && echo won > p$i.won || :; } & done; wait
[ "$(ls p?.won | wc -l | tr -d ' ')" = 1 ] || fail "competing landings: $(ls p?.won | tr '\n' ' ') won"
python3 "$HIST_CHECK" count .mochi/log 7 || fail "competing landings: main history differs"
for i in 1 2 3 4 5 6; do
  [ -f p$i.won ] && continue
  grep -q '^private proposal P-' p$i.out || fail "p$i was not refused privately: $(cat p$i.out)"
  [ "$(cat ws/p$i/p$i.txt)" = "p$i" ] || fail "p$i lost its edit"
  refreshes p$i; lands p$i
done
python3 "$HIST_CHECK" count .mochi/log 12 || fail "each competing edit should land once"
for i in 1 2 3 4 5 6; do [ "$($M show p$i.txt)" = "p$i" ] || fail "competing landing p$i"; done
$M log --json | python3 -c 'import json,sys
rows = json.load(sys.stdin)["changes"]
assert [(r["id"], r["deps"]) for r in rows] == [(i, [i-1] if i > 1 else []) for i in range(1, 13)], rows' || fail "main is not one chain"

# the event log: one JSON object per line. Landings are recorded once, refusals not at all
E=.mochi/events.jsonl
[ "$(grep -c '"event":"land"' $E)" = 11 ] || fail "land events"
grep -Eq '"event":"(flag|conflict|resolve)"' $E && fail "a refusal was recorded as a public event"
grep -q '"event":"workspace_rm","workspace":"alice"' $E || fail "rm event"
python3 -c "import json,sys; [json.loads(l) for l in open('$E')]" || fail "event log is not JSONL"
echo "checked landings, private refusals and competing landings: ok"

}

# declaration-level edits in one file (C14 P5): b's proof uses the definition a changed, c's
# does not. Neither is accepted on the old base; both keep a's edit once refreshed.
decl() {
section p5
workspaces a b c
sed -i.bak 's/def foo : Nat := 1/def foo : Nat := 0 + 1/' ws/a/decl/D.lean
sed -i.bak '6s/  rfl/  simp [foo]/' ws/b/decl/D.lean
sed -i.bak '9s/  rfl/  exact rfl/' ws/c/decl/D.lean
rm -f ws/*/decl/D.lean.bak
lands a; has "$out" '"decl_stale":\[\]'
for w in b c; do refused $w decl/D.lean; done
for w in b c; do refreshes $w; lands $w; has "$out" '"decl_stale":\[\]'; done
$M show decl/D.lean > D.now
for want in 'foo : Nat := 0 + 1' 'simp \[foo\]' 'exact rfl'; do grep -q "$want" D.now || fail "p5 lost: $want"; done
}

# reads of a file that was removed and then created again show its path
recreated() {
section sk
workspaces a c
rm ws/a/d/F.txt; lands a
printf 'a12\nb\n' > ws/a/d/F.txt; lands a
echo y >> ws/c/G.txt
refused c G.txt --read d/F.txt
refreshes c; cmp ws/a/d/F.txt ws/c/d/F.txt || fail "refresh kept the removed file's text"
lands --read d/F.txt c; has "$out" '"reads":\["d/F.txt"\]'
if grep -q "removed file" .mochi/events.jsonl; then fail "event log has a removed-file placeholder"; fi
}

# three agents edit the same place (E1 run r3): the edits of the two that lose are never
# dropped, and main holds all three once each has been decided on main's head
three() {
section r3
workspaces a1 a2 a3
r3() {
  printf 'import x\n\ndef a():\n    return 1\n\n'
  for f in "$@"; do printf 'def %s():\n    return "%s"\n\n' $f $f; done
  printf 'def z():\n    return 26\n'
}
r3 one > ws/a1/o.py; r3 two > ws/a2/o.py; r3 three > ws/a3/o.py
lands a1
for w in a2 a3; do refused $w o.py; overlaps $w o.py; done
workspaces fix2 fix3
r3 one two > ws/fix2/o.py; r3 one three > ws/fix3/o.py
lands fix2
refused fix3 o.py; overlaps fix3 o.py; has "$out" 'def two'; has "$out" 'def three'
workspaces fix4; r3 one two three > ws/fix4/o.py; lands fix4
r3 one two three > want; $M show o.py | cmp - want || fail "an edit was dropped"
}

# 699's shape, the incident that blocked the fleet: two workspaces independently add the
# same path. The second would give main two entries at one path and make every path on it
# unreadable. It is refused by name, and every read of main still answers.
samepath() {
section tc
workspaces a b
printf 'hello\n' > ws/a/x.txt; lands a
printf 'hello\n' > ws/b/x.txt
before=$(store_sum)
run $M land b; code 1; has "$err" "directory-tree conflicts"; has "$err" "x.txt"; has "$err" "^private proposal P-"
[ "$before" = "$(store_sum)" ] || fail "a refused tree conflict wrote to the store"
overlaps b "(the directory tree)"
run $M show keep.txt; code 0; has "$out" base
run $M show x.txt; code 0; has "$out" hello
run $M show; code 0; [ "$(printf '%s\n' "$out" | grep -c '^x.txt$')" = 1 ] || fail "x.txt is listed twice"
for fq in files conflicts tree histories raws bundle changes "blame keep.txt" "raw keep.txt" "history keep.txt" "search base" "change 1"; do
  run $M forge $fq; code 0; [ -n "$out" ] || fail "forge $fq answered nothing"
done
run $M forge conflicts; code 0; has "$out" '"conflicts":\[\]'
echo "same-path additions: refused by name, main still reads: ok"
}

# `--from` carries exactly what `workspace status` reports into a checkout the server based
# itself (C27-R-land-on-conflicted-base, option D), with nothing copied by hand
carry() {
section mv
workspaces other mine
printf 'def a():\n    return 7\n' > ws/other/lib.py; lands other
printf 'MY EDIT\n' > ws/mine/keep.txt
printf 'my new file\n' > ws/mine/added.txt
rm ws/mine/gone.txt
refused mine keep.txt
run $M workspace new fresh --base head --from mine; code 0
has "$out" "carried 2 changed or added and 1 removed path(s) from mine into fresh"
[ "$(cat ws/fresh/keep.txt)" = "MY EDIT" ] || fail "the move dropped the edit to keep.txt"
[ "$(cat ws/fresh/added.txt)" = "my new file" ] || fail "the move dropped the added file"
[ ! -e ws/fresh/gone.txt ] || fail "the move did not carry the removal of gone.txt"
cmp ws/fresh/lib.py ws/other/lib.py || fail "the move carried something it should not have: lib.py is not mine's edit"
lands fresh
[ "$($M show keep.txt)" = "MY EDIT" ] || fail "keep.txt did not land"
[ "$($M show added.txt)" = "my new file" ] || fail "added.txt did not land"
run $M show gone.txt; code 1                      # the removal landed
$M show lib.py | cmp - ws/other/lib.py || fail "the move undid another landing"
echo "move to main's head: every edit carried, nothing else: ok"
}

# `mochi refresh`
refresh() {
section rf
workspaces a d e
sed -i.bak 's/return 1/return 10/' ws/a/lib.py; rm ws/a/gone.txt ws/a/lib.py.bak
lands a
# unlanded edits are kept, main's edits and removals arrive, and the result lands
sed -i.bak 's/return 2/return 20/' ws/d/lib.py; rm ws/d/lib.py.bak
refused d lib.py
run $M refresh d; code 0; has "$out" "moved from change 1 to change 2"
grep -q 'return 20' ws/d/lib.py && grep -q 'return 10' ws/d/lib.py || fail "refresh merge"
[ ! -e ws/d/gone.txt ] || fail "refresh kept a file main removed"
grep -q '"event":"refresh","workspace":"d"' .mochi/events.jsonl || fail "refresh event"
lands d
[ "$($M show lib.py | tail -1)" = "    return 20" ] || fail "refreshed landing content"
[ "$($M show lib.py | sed -n 2p)" = "    return 10" ] || fail "refreshed landing kept main's edit"
# an edit that conflicts with main: refused with both sides, workspace untouched, no event
sed -i.bak 's/return 1/return 99/' ws/e/lib.py; rm ws/e/lib.py.bak
overlaps e lib.py; has "$out" '"sides":\[{"path":"lib.py"'; has "$out" 'return 99'; has "$out" 'return 10'
grep -q '"event":"refresh","workspace":"e"' .mochi/events.jsonl && fail "a refused refresh logged an event"
echo "refresh: ok"
}

# C15b: build-graph read sets. C imports B imports A, in a Lake package whose graph is read
# from the headers (HeaderGraph), or from WS/.mochi/imports as tools/lake_imports.py writes
# it. A change that edits only C, never opening A, does not land over a new A unseen, and
# what does land records the whole closure as read.
graph() {
section c15b
workspaces x y g z u v
printf 'def a := 2\n' > ws/x/pkg/P/A.lean; lands x
closure="pkg/P/A.lean pkg/P/B.lean pkg/P/C.lean pkg/lean-toolchain"
printf 'module\n\npublic import P.B\ndef c := b + 1\n' > ws/y/pkg/P/C.lean
refused y pkg/P/C.lean; refreshes y
lands y; has "$out" '"build_reads":\["pkg/P/C.lean"'   # the edited root comes first
set_is "$out" build_reads "$closure"
printf 'module\n\npublic import P.B\ndef c := b + 2\n' > ws/y/pkg/P/C.lean; cp ws/y/pkg/P/C.lean C.next
refreshes g; cp C.next ws/g/pkg/P/C.lean
printf 'pkg/P/A.lean\tpkg/lean-toolchain\npkg/P/B.lean\tpkg/P/A.lean\tpkg/lean-toolchain\npkg/P/C.lean\tpkg/P/B.lean\tpkg/lean-toolchain\n' > ws/g/.mochi/imports
lands g; has "$out" '"build_reads":\["pkg/P/C.lean"'
set_is "$out" build_reads "$closure"
# a .mochi/imports with no edges turns the graph off
printf 'import P.A\ndef d := 4\n' > ws/z/pkg/P/D.lean; printf 'off\n' > ws/z/.mochi/imports
refused z pkg/P/D.lean; refreshes z
lands z; has "$out" '"build_reads":\["pkg/P/D.lean"\]'
# a toolchain bump reaches every in-flight Lean change
refreshes u; refreshes v
printf 'leanprover/lean4:v4.35.0\n' > ws/u/pkg/lean-toolchain; lands u
printf 'import P.A\ndef b := a + 1\n' > ws/v/pkg/P/B.lean
refused v pkg/P/B.lean; refreshes v
[ "$(cat ws/v/pkg/lean-toolchain)" = 'leanprover/lean4:v4.35.0' ] || fail "refresh did not bring the toolchain"
lands v; set_is "$out" build_reads "pkg/P/A.lean pkg/P/B.lean pkg/lean-toolchain"
echo "C15b build-graph reads: ok"

}

# Obligations need a genesis whose main still holds them: no landing can add one.
proofs() {
cd "$T"; mkdir -p proofs psrc
printf 'namespace D\n\ntheorem one : 1 + 1 = 2 := by\n  sorry\n\ntheorem two : 2 = 2 := by\n  sorry\n\ndef k : Nat := 1\n\nend D\n' > psrc/D.lean
checked_store "$M" proofs psrc || fail "genesis with obligations"
cp -R proofs/.mochi proofs.seed

# C14 P6: sorry obligations as a claimable queue
cd "$T/proofs"
run $M obligations --json; code 4; has "$out" '"decl":"D.one"'; has "$out" '"holder":null'
O=$(printf '%s' "$out" | python3 -c "import json,sys; print(json.load(sys.stdin)['obligations'][0]['id'])")
for a in a1 a2 a3 a4; do $M claim "$O" --workspace $a --json > claim.$a 2>/dev/null & done; wait
[ "$(cat claim.a1 claim.a2 claim.a3 claim.a4 | grep -c '"ok":true')" = 1 ] || fail "exactly one claim wins"
holder=$(cat claim.a1 claim.a2 claim.a3 claim.a4 | grep '"ok":true' | python3 -c "import json,sys; print(json.load(sys.stdin)['holder'])")
run $M obligations --json; has "$out" "\"holder\":\"$holder\""
other=a1; [ "$holder" = a1 ] && other=a2
run $M release "$O" --workspace $other; code 1
run $M release "$O" --workspace "$holder" --json; code 0; has "$out" '"holder":null'
run $M claim "$O" --workspace $other; code 0
run $M claim Nope@0 --workspace a1; code 1
workspaces w
sed -i.bak '4s/  sorry/  rfl/' ws/w/D.lean; rm ws/w/D.lean.bak
before=$(store_sum)
run $M land w; code 1; has "$err" "Lean text gate: D.lean"    # one proof is still missing
[ "$before" = "$(store_sum)" ] || fail "the text gate's refusal wrote to the store"
sed -i.bak '7s/  sorry/  rfl/' ws/w/D.lean; rm ws/w/D.lean.bak
lands w
run $M obligations --json; code 0; has "$out" '"obligations":\[\]'
grep -q '"event":"claim"' .mochi/events.jsonl && grep -q '"event":"release"' .mochi/events.jsonl || fail "queue events"

# C14 P4: two proofs of the same statement. The first to land stays, the second stays
# private, and a competing definition is shown as a conflict rather than chosen for anyone
mkdir "$T/p4"; mv "$T/proofs.seed" "$T/p4/.mochi"; cd "$T/p4"
workspaces a b e
sed -i.bak 's/  sorry/  rfl/' ws/a/D.lean
sed -i.bak 's/  sorry/  exact rfl/' ws/b/D.lean
sed -i.bak 's/  sorry/  rfl/; s/def k : Nat := 1/def k : Nat := 3/' ws/e/D.lean
rm -f ws/*/D.lean.bak
lands a
refused b D.lean; overlaps b D.lean
$M show D.lean | cmp - ws/a/D.lean || fail "p4 kept the first-landed proof"
refused e D.lean; overlaps e D.lean; has "$out" '-def k : Nat := 3'; has "$out" '+def k : Nat := 1'
$M show D.lean | cmp - ws/a/D.lean || fail "a competing definition reached main"
echo "obligation queue and competing proofs: ok"
}

# Publication is checked before landing. Exercise semantic refusals and a clean retry.
fingerprint() { sh "$TOOLS/fingerprint_test.sh"; }

for p in fingerprint core proofs; do part $p; done
finish; parts=
for p in graph decl recreated three samepath carry refresh; do part $p; done
finish

echo "agent workflow: ok"
