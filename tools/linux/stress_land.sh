#!/bin/sh
# C13 part 6: N workspaces landing at once on one repo, with no lock held across an agent's turn.
# Usage: stress_land.sh MOCHI DIR [ROUNDS]     (DIR on ext4; run for N = 3, 5 and 8)
# Uses the C13 agent CLI (docs/c13-spec.md part 2): `mochi workspace new <name> --base <change>`,
# `mochi land --json`, `mochi log`. Exits 3 if that CLI is missing.
#
# Each round, for N in 3 5 8: every workspace edits its own file and one file shared by all, then
#  - half the workspaces land at the same instant while the other half stay mid-turn (edited,
#    not landed);
#  - the landers must all return within LAND_SECS (a land never waits on another agent's turn);
#  - then the rest land at once.
# Checks after each round: every land exited 0 with JSON; every acknowledged change is in the log
# (no acknowledged change lost); shared-file overlaps are reported as conflicts, not failures;
# `mochi log` reads the store and `mochi recover` finds nothing to repair.
set -u
M=$1; DIR=$2; ROUNDS=${3:-20}; LAND_SECS=${LAND_SECS:-30}
"$M" workspace new __probe --base main --json >/dev/null 2>&1 || {
  echo "stress_land: blocked: \`mochi workspace new\` / \`mochi land\` (C13 part 2, m1-forge) not in this build" >&2; exit 3; }
fail=0
for N in 3 5 8; do
  R="$DIR/stress-$N"; rm -rf "$R"; mkdir -p "$R"; cd "$R"
  "$M" init >/dev/null; mkdir base; echo shared > base/shared.txt; "$M" snapshot base >/dev/null
  acked=0
  for round in $(seq 1 "$ROUNDS"); do
    for i in $(seq 1 "$N"); do
      "$M" workspace new "w$i-$round" --base main --json > "ws.$i.json" || { echo "FAIL N=$N: workspace new"; fail=1; }
      ws=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["path"])' "ws.$i.json")
      echo "w$i r$round" >> "$ws/own-$i.txt"; echo "w$i r$round" >> "$ws/shared.txt"
      echo "$ws" > "path.$i"
    done
    half=$(( (N + 1) / 2 ))
    t0=$(date +%s)
    for i in $(seq 1 "$half"); do (cd "$(cat path.$i)" && "$M" land --json > "$R/land.$i.json" 2>"$R/land.$i.err"; echo $? > "$R/rc.$i") & done
    wait; t1=$(date +%s)
    [ $((t1 - t0)) -le "$LAND_SECS" ] || { echo "FAIL N=$N round $round: landing took $((t1 - t0))s while others were mid-turn"; fail=1; }
    for i in $(seq $((half + 1)) "$N"); do (cd "$(cat path.$i)" && "$M" land --json > "$R/land.$i.json" 2>"$R/land.$i.err"; echo $? > "$R/rc.$i") & done
    wait
    for i in $(seq 1 "$N"); do
      [ "$(cat rc.$i)" = 0 ] || { echo "FAIL N=$N round $round: land exited $(cat rc.$i): $(head -c 300 land.$i.err)"; fail=1; continue; }
      python3 -c 'import json,sys; json.load(open(sys.argv[1]))' "land.$i.json" || { echo "FAIL N=$N: land output is not JSON"; fail=1; continue; }
      acked=$((acked + 1))
    done
    inlog=$("$M" log | grep -c '^change')
    [ "$inlog" -ge $((acked + 1)) ] || { echo "FAIL N=$N round $round: $acked acknowledged lands, $((inlog - 1)) in the log"; fail=1; }
  done
  "$M" log >/dev/null || { echo "FAIL N=$N: mochi log cannot read the store"; fail=1; }
  before=$(cat .mochi/log .mochi/objects | cksum); "$M" recover >/dev/null
  [ "$before" = "$(cat .mochi/log .mochi/objects | cksum)" ] || { echo "FAIL N=$N: recover changed the store"; fail=1; }
  echo "stress_land N=$N: $ROUNDS rounds, $acked lands acknowledged, $(grep -l '"conflicts": *\[[^]]' land.*.json 2>/dev/null | wc -l) reporting conflicts in the last round"
done
exit $fail
