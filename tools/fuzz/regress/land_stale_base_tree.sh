#!/bin/sh
# C31-R-stale-base-tree: a land from a base BEHIND head must not produce a change whose own TREE
# carries the base's copies of paths the workspace never touched.
#
# That tree is what the statement gate reads, and it is what turned fastlane's 2189 red: landed
# from a base before host's 2186-2188, its tree dropped snapOnFolded_nil, landStoreFolded_nil,
# doSnapshotFolded_nil and CObj.withModeEdits_nil from three files the workspace never opened.
# Main's HEAD was never damaged -- the auto-join merges both lanes -- so the third assertion
# below pins that down, and a fix cannot pass by breaking the join instead.
#
# THROUGH A DAEMON, with --remote, because that is the path every agent on this fleet lands by
# and the one the fix is in (`remoteAgent` in Main.lean, the only place every remote agent
# command passes through). The local no-daemon land still forks: fixing that reaches the 20+
# files that hold a `landChecked` twin behind its own `baseOn` gate, which is recorded on the
# board item as remaining work rather than hidden here.
#
# The contract (the lead's decision): the landed change's tree is head's tree plus this
# workspace's own edits. No new refusals, and `stale`/`conflicted` keep their read/write-overlap
# meaning -- this lane neither read nor wrote b.txt, so `flags: clean` is correct and asserted.
# Usage: tools/fuzz/regress/land_stale_base_tree.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
D=${2:-$B/mochid}
fail_setup() { echo "setup: $1"; exit 2; }
[ -x "$M" ] || fail_setup "no mochi at $M (lake build mochi; check the exec bit)"
[ -x "$D" ] || fail_setup "no mochid at $D (lake build mochid; check the exec bit)"
T=$(mktemp -d)
PORT=$((21000 + $$ % 9000))
U="http://127.0.0.1:$PORT"
# Reap by CWD under this run's directory, never by port: matching on --port has killed another
# agent's daemon that later took a port this harness had used.
cleanup() {
  for p in $(pgrep -x mochid 2>/dev/null); do
    case "$(readlink /proc/$p/cwd 2>/dev/null)" in "$T"/*) kill -9 "$p" 2>/dev/null ;; esac
  done
  rm -rf "$T"
}
trap cleanup EXIT INT TERM
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; export MOCHI_DISK_FLOOR

mkdir -p "$T/store" || fail_setup "cannot make the store dir"
( cd "$T/store" && $M init >/dev/null 2>&1 ) || fail_setup "mochi init failed"
# The daemon's own lifetime is bounded: a trap cannot save us if this script is killed without a
# signal, which is how eight lab daemons once leaked overnight.
( cd "$T/store" && nohup timeout -s KILL 900 "$D" serve --hot --port "$PORT" > "$T/d.log" 2>&1 & )
k=0
while [ $k -lt 180 ]; do sleep 1; grep -q "ready on" "$T/d.log" && break; k=$((k+1)); done
grep -q "ready on" "$T/d.log" || { tail -2 "$T/d.log"; fail_setup "the daemon never became ready"; }

C="$T/c"; mkdir -p "$C" || fail_setup "cannot make the client dir"
cd "$C" || fail_setup "cannot enter $C"

$M workspace new seed --base head --remote "$U" >/dev/null 2>&1 || fail_setup "workspace new seed"
printf 'A1\n' > ws/seed/a.txt
printf 'B1\n' > ws/seed/b.txt
$M land --agent seed --intent "seed a and b" seed --remote "$U" >/dev/null 2>&1 \
  || fail_setup "the seed land failed"
N0=$($M log -n 1 --remote "$U" | awk '{print $1}')
[ -n "$N0" ] || fail_setup "no seed change"

# Lane one advances b.txt, so head moves past N0.
$M workspace new other --base "$N0" --remote "$U" >/dev/null 2>&1 || fail_setup "workspace new other"
printf 'B2-newer\n' > ws/other/b.txt
$M land --agent other --intent "change b only" other --remote "$U" >/dev/null 2>&1 \
  || fail_setup "lane one's land failed"
N1=$($M log -n 1 --remote "$U" | awk '{print $1}')
[ "$N1" != "$N0" ] || fail_setup "b.txt's landing did not advance the head"

# Lane two is STALE: still based on N0, and it only ever touches a.txt.
$M workspace new mine --base "$N0" --remote "$U" >/dev/null 2>&1 || fail_setup "workspace new mine"
printf 'A2\n' > ws/mine/a.txt
LAND=$($M land --agent mine --intent "change a only, from a base behind head" mine --remote "$U" 2>&1)
N2=$(printf '%s\n' "$LAND" | grep -oE 'change [0-9]+ landed' | grep -oE '[0-9]+' | head -1)
[ -n "$N2" ] || { printf '%s\n' "$LAND" | tail -3
  echo "REPRODUCED: the land produced no change; the contract adds no new refusals"; exit 1; }

rc=0
$M workspace new at2 --base "$N2" --remote "$U" >/dev/null 2>&1 \
  || fail_setup "cannot check out change $N2"
GOT_B=$(cat "ws/at2/b.txt" 2>/dev/null)
GOT_A=$(cat "ws/at2/a.txt" 2>/dev/null)

# 1. The untouched path comes from HEAD, not from the stale base. This is the defect.
if [ "$GOT_B" = "B2-newer" ]; then
  echo "ok: b.txt in change $N2 came from head"
else
  echo "REPRODUCED: b.txt in change $N2 is '$GOT_B', expected 'B2-newer' -- the landed change"
  echo "REPRODUCED: took its base's copy of a path the workspace never touched. The statement"
  echo "REPRODUCED: gate reads this tree, which is what turns a numbered head red (2189)."
  rc=1
fi

# 2. And the workspace's own edit survived.
if [ "$GOT_A" = "A2" ]; then
  echo "ok: a.txt in change $N2 is the workspace's own edit"
else
  echo "REPRODUCED: a.txt in change $N2 is '$GOT_A', expected 'A2' -- the fix dropped the edit"
  rc=1
fi

# 3. Flags keep their read/write-overlap meaning: nothing here read or wrote b.txt.
if printf '%s\n' "$LAND" | grep -q 'flags: clean'; then
  echo "ok: flags clean, as the read/write-overlap meaning requires"
else
  echo "REPRODUCED: flags were not clean though nothing read or wrote b.txt:"
  printf '%s\n' "$LAND" | grep -i flags | sed 's/^/      /'
  rc=1
fi

# 4. Main's head still holds both lanes, so a fix cannot pass by breaking the join.
$M workspace new athead --base head --remote "$U" >/dev/null 2>&1 || fail_setup "cannot check out head"
HA=$(cat ws/athead/a.txt 2>/dev/null); HB=$(cat ws/athead/b.txt 2>/dev/null)
if [ "$HA" = "A2" ] && [ "$HB" = "B2-newer" ]; then
  echo "ok: main's head still has both lanes (a=A2 b=B2-newer)"
else
  echo "REPRODUCED: main's head lost a lane: a.txt='$HA' b.txt='$HB', expected A2 and B2-newer"
  rc=1
fi

[ $rc -eq 0 ] && echo "land_stale_base_tree: pass" || echo "land_stale_base_tree: FAIL"
exit $rc
