#!/bin/sh
# C13 part 6: N workspaces landing at once on one repo, with no lock held across an agent's turn,
# and each land's read set taken from the fanotify capture (docs/linux.md).
# Usage: stress_land.sh MOCHI MOCHI_READS DIR [ROUNDS]   (as root, DIR on ext4; N = 3, 5, 8)
#   MOCHI        the mochi binary
#   MOCHI_READS  the capture binary (tools/linux/mochi-reads.c), run here on DIR
#
# Each round, for each N: every workspace (`mochi workspace new wI-R --base head`) is edited by a
# simulated agent that reads its neighbour's file `doc-J.txt` (J = I mod N + 1) and appends a line
# to its own `doc-I.txt`. The edits never conflict (one writer per file), so `main` keeps a
# conflict-free head; a land whose neighbour landed first in the same round is flagged stale.
# (Edits that conflict leave `main` with a conflicted head, and workspaces made from that head can
# land only while the frontier is unchanged: one lander per round, by design.) Then:
#  - half the workspaces land at the same instant while the other half stay mid-turn (edited,
#    not landed); the landers must all return within LAND_SECS: a land never waits on another
#    agent's turn (the store lock is held for one `mochi` process only);
#  - the rest land at once.
# Two more workspaces per N check that a read set starts at the workspace's start mark, not at
# the start of the capture (ReadCapture.sliceReadSet): `keep` is made once and lands every round,
# and `again` is removed and re-made under the same name every round. Each round both read
# `doc-K.txt` (K = round mod N + 1) and append to their own file, so their reads must be exactly
# that round's {doc-K.txt, keep.txt} / {doc-K.txt, again.txt}: none of an earlier round's reads.
# (In round 1 the own file is new, not on the base, so it is not reported as read.)
# Checks: every land exits 0 or 3 (landed; 3 = flagged stale or conflicted) with one JSON object;
# its `reads` are exactly {doc-I.txt, doc-J.txt}: the capture saw the agent's opens (an open for
# append counts), not mochi's own walk or other workspaces'; some lands are flagged stale;
# every acknowledged land is a change in the log;
# `mochi log` reads the store; `mochi recover` changes nothing.
set -u
M=$1; CAP=$2; DIR=$3; ROUNDS=${4:-10}; LAND_SECS=${LAND_SECS:-60}
fail=0
for N in 3 5 8; do
  R="$DIR/stress-$N"; rm -rf "$R"; mkdir -p "$R/base"; cd "$R"
  "$M" init >/dev/null
  for i in $(seq 1 "$N"); do echo "doc $i" > "base/doc-$i.txt"; done
  "$M" snapshot base >/dev/null
  "$CAP" "$R" > "$R/reads.log" 2>/dev/null & cap=$!
  export MOCHI_READS_LOG="$R/reads.log"
  sleep 1
  acked=0; flagged=0
  "$M" workspace new keep --base head --json > new.keep.json 2>&1 || { echo "FAIL N=$N: workspace new keep: $(cat new.keep.json)"; fail=1; }
  for round in $(seq 1 "$ROUNDS"); do
    K=$((round % N + 1))
    if [ "$round" -gt 1 ]; then "$M" workspace rm again >/dev/null || { echo "FAIL N=$N round $round: workspace rm again"; fail=1; }; fi
    "$M" workspace new again --base head --json > new.again.json 2>&1 || { echo "FAIL N=$N round $round: workspace new again: $(cat new.again.json)"; fail=1; }
    (cd ws/again && cat "doc-$K.txt" >/dev/null && echo "again r$round" >> again.txt)
    (cd ws/keep && cat "doc-$K.txt" >/dev/null && echo "keep r$round" >> keep.txt)
    for i in $(seq 1 "$N"); do
      ws="w$i-$round"
      "$M" workspace new "$ws" --base head --json > "new.$i.json" 2>&1 || { echo "FAIL N=$N round $round: workspace new: $(cat new.$i.json)"; fail=1; }
      (cd "ws/$ws" && cat "doc-$((i % N + 1)).txt" >/dev/null && echo "w$i r$round" >> "doc-$i.txt")
    done
    half=$(( (N + 1) / 2 ))
    t0=$(date +%s)
    pids=""
    for i in $(seq 1 "$half"); do ("$M" land "w$i-$round" --json > "land.$i.json" 2>"land.$i.err"; echo $? > "rc.$i") & pids="$pids $!"; done
    ("$M" land again --json > land.again.json 2>land.again.err; echo $? > rc.again) & pids="$pids $!"
    wait $pids; t1=$(date +%s)
    [ $((t1 - t0)) -le "$LAND_SECS" ] || { echo "FAIL N=$N round $round: landing took $((t1 - t0))s while others were mid-turn"; fail=1; }
    pids=""
    for i in $(seq $((half + 1)) "$N"); do ("$M" land "w$i-$round" --json > "land.$i.json" 2>"land.$i.err"; echo $? > "rc.$i") & pids="$pids $!"; done
    ("$M" land keep --json > land.keep.json 2>land.keep.err; echo $? > rc.keep) & pids="$pids $!"
    wait $pids
    for w in keep again; do
      rc=$(cat "rc.$w")
      case "$rc" in 0|3) ;; *) echo "FAIL N=$N round $round: land $w exited $rc: $(head -c 300 land.$w.json land.$w.err)"; fail=1; continue;; esac
      own=""; [ "$round" -gt 1 ] && own="$w.txt"
      res=$(python3 - "land.$w.json" "doc-$K.txt" $own <<'EOF'
import json, sys
d = json.load(open(sys.argv[1]))
want = sorted(sys.argv[2:]); got = sorted(d.get("reads", []))
print("ok" if got == want else f"reads {got}, want {want}", "flagged" if d.get("flags") != ["clean"] else "")
EOF
)
      case "$res" in ok*) acked=$((acked + 1)); case "$res" in *flagged*) flagged=$((flagged + 1));; esac;;
        *) echo "FAIL N=$N round $round: $w $res"; fail=1;; esac
    done
    for i in $(seq 1 "$N"); do
      rc=$(cat "rc.$i")
      case "$rc" in 0|3) ;; *) echo "FAIL N=$N round $round: land w$i exited $rc: $(head -c 300 land.$i.json land.$i.err)"; fail=1; continue;; esac
      res=$(python3 - "land.$i.json" "$i" "$N" <<'EOF'
import json, sys
d = json.load(open(sys.argv[1])); i, n = int(sys.argv[2]), int(sys.argv[3])
want = sorted({f"doc-{i}.txt", f"doc-{i % n + 1}.txt"})
got = sorted(d.get("reads", []))
print("ok" if got == want else f"reads {got}, want {want}", "flagged" if d.get("flags") != ["clean"] else "")
EOF
)
      case "$res" in ok*) acked=$((acked + 1)); case "$res" in *flagged*) flagged=$((flagged + 1));; esac;;
        *) echo "FAIL N=$N round $round: w$i $res"; fail=1;; esac
    done
    inlog=$("$M" log | grep -c '^change')
    [ "$inlog" -ge $((acked + 1)) ] || { echo "FAIL N=$N round $round: $acked acknowledged lands, $((inlog - 1)) changes in the log"; fail=1; }
  done
  kill "$cap" 2>/dev/null
  "$M" log >/dev/null || { echo "FAIL N=$N: mochi log cannot read the store"; fail=1; }
  before=$(cat .mochi/log .mochi/objects | cksum); "$M" recover >/dev/null
  [ "$before" = "$(cat .mochi/log .mochi/objects | cksum)" ] || { echo "FAIL N=$N: recover changed the store"; fail=1; }
  [ "$flagged" -gt 0 ] || { echo "FAIL N=$N: no land was flagged stale"; fail=1; }
  echo "stress_land N=$N: $ROUNDS rounds, $acked lands acknowledged ($flagged flagged), $(( $("$M" log | grep -c '^change') - 1 )) changes in the log"
done
exit $fail
