#!/usr/bin/env bash
# C27-R-planlane: where does a landing's time go before its planner child is forked?
# Starts a mochid on a PRODUCTION COPY, makes a workspace against it, edits one file
# and lands it, then prints the daemon's own `attempt` phase line.
# usage: landprobe.sh BINARY SEED OUTDIR [EXTRA_MOCHID_ARGS...]
set -u -o pipefail
BIN=$(readlink -f "$1"); SEED=$(readlink -f "$2"); OUT=$(readlink -m "$3"); shift 3
PORT=${PORT:-7998}
CLI=${CLI:-mochi}
[ -e "$OUT" ] && { echo "landprobe: $OUT exists" >&2; exit 2; }
mkdir -p "$OUT/store/.mochi" "$OUT/ws"
cp --reflink=auto "$SEED/.mochi/objects" "$SEED/.mochi/log" "$OUT/store/.mochi/"
cd "$OUT/store"
{ time "$BIN" flags-table ; } >> "$OUT/run.log" 2>&1 || { echo "flags-table failed" >&2; exit 1; }
"$BIN" serve --port "$PORT" --hot "$@" > "$OUT/daemon.out" 2> "$OUT/journal.log" &
DPID=$!
trap 'kill -KILL $DPID 2>/dev/null' EXIT
for _ in $(seq 1 900); do
  grep -q "^mochid: ready" "$OUT/journal.log" 2>/dev/null && break
  kill -0 $DPID 2>/dev/null || { echo "daemon died" >&2; tail -20 "$OUT/journal.log" >&2; exit 1; }
  sleep 1
done
grep -m1 "^mochid: ready" "$OUT/journal.log"
# Sample the daemon's forked planner children: when each appeared, from
# /proc starttime (ticks since boot), against the daemon's own. This includes
# boot and earlier commands; it is not a request-to-child or fork latency.
# ../c27-child-start/probe.py also records the client command's start.
HZ=$(getconf CLK_TCK)
DSTART=$(awk '{print $22}' /proc/$DPID/stat)
echo "daemon pid=$DPID starttime_ticks=$DSTART hz=$HZ" > "$OUT/forks.log"
( while kill -0 $DPID 2>/dev/null; do
    for t in /proc/$DPID/task/*/children; do
      [ -r "$t" ] || continue
      for cp in $(cat "$t" 2>/dev/null); do
        case "$cp" in ''|*[!0-9]*) continue;; esac
        grep -q " child=$cp " "$OUT/forks.log" 2>/dev/null && continue
        cs=$(awk '{print $22}' /proc/$cp/stat 2>/dev/null) || continue
        [ -n "$cs" ] || continue
        echo " child=$cp starttime_ticks=$cs after_daemon_s=$(awk -v a=$DSTART -v b=$cs -v h=$HZ 'BEGIN{printf "%.2f", (b-a)/h}') " >> "$OUT/forks.log"
      done
    done
    sleep 0.05
  done ) &
SAMPLER=$!
U="http://127.0.0.1:$PORT"
cd "$OUT/ws"
echo "== workspace new ==" | tee -a "$OUT/run.log"
( time "$CLI" workspace new probe --base head --remote "$U" ) >> "$OUT/run.log" 2>&1 \
  || { echo "workspace new failed" >&2; tail -5 "$OUT/run.log" >&2; exit 1; }
printf '\n<!-- C27-R-planlane land probe, never landed upstream -->\n' >> ws/probe/README.md
echo "== refresh ==" | tee -a "$OUT/run.log"
( time "$CLI" refresh probe --remote "$U" ) >> "$OUT/run.log" 2>&1 || true
echo "== land ==" | tee -a "$OUT/run.log"
( time "$CLI" land probe --agent planner --intent "C27-R-planlane land probe on a production copy" --remote "$U" ) >> "$OUT/run.log" 2>&1 || true
sleep 2
kill -KILL $DPID 2>/dev/null || true
wait $DPID 2>/dev/null
kill -KILL $SAMPLER 2>/dev/null || true
trap - EXIT
{
  echo "== forked planner children (when each appeared) =="; cat "$OUT/forks.log" 2>/dev/null || true
  echo "== attempt phase lines =="; grep '^mochid: attempt ' "$OUT/journal.log" || echo "(none: baseline binary has no attempt line)"
  echo "== request journal =="; grep '^mochid: request ' "$OUT/journal.log" || true
  echo "== other daemon lines =="; grep '^mochid: ' "$OUT/journal.log" | grep -vE 'attempt |request ' || true
  echo "== client timings =="; cat "$OUT/run.log"
} > "$OUT/summary.txt"
cat "$OUT/summary.txt"
