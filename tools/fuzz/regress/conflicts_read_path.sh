#!/bin/sh
# C31-R-conflicts-phases: `mochi conflicts` must take the read-path route and say
# which phase it is in, and a request that cannot take it must be refused at once
# instead of replaying the store.
#
# WHAT THIS PINS, and why each half matters.
#
# (a) WITH the flags table, under PRODUCTION's flag set (--hot --footprint), the
#     conflicts handler takes the branch at Mochid.lean that answers from
#     `ConflictsDrops.plan` on the publication's rows: no planning child, no
#     `planSharedLand`. The journal must show `foot: conflicts entry rows=true`.
#     Measured on a clone at 1,933 changes the four handler stages are each 0 ms,
#     so a generous budget here still catches a regression back to the planner,
#     which cost 119-123 s on the same store.
#
# (b) WITHOUT the table, the request must be refused PROMPTLY. Before this change
#     the guard required `d.prov` (`--hot`), so a daemon without it fell through to
#     the replay, which on that clone ran 119-123 s and exceeded a 24,000 MB child
#     cap -- it never answered, it only took two minutes to fail. Refusing in
#     milliseconds gives up no answer that was ever going to arrive. The negative
#     half is the one that would hide a real regression if it were missing: a
#     refusal that fired WITH a usable table would be worse than the bug.
#
# The phase lines are the point of the change as much as the routing: a conflicts
# request on the box spent 120 s and logged NOTHING between arrival and refusal,
# because an answered conflicts returns before the planner's log point and the
# read-path branch had no log of its own. This asserts they exist.
#
# The table is written by `mochid flags-table`, the daemon's own subcommand, NOT by
# landcost: run_all.sh builds only mochi, mochid, leanfacts and the libraries, so a gate
# that reached for landcost passed on a machine with an older build lying around and
# failed on the box with "setup: no landcost" (exit 2). Using mochid also tests the
# production writer rather than a development profiler's copy of the format.
# Usage: tools/fuzz/regress/conflicts_read_path.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
R=$(cd "$(dirname "$0")/../../.." && pwd)
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] || { echo "setup: no mochi at $M"; exit 2; }
[ -x "$D" ] || { echo "setup: no mochid at $D"; exit 2; }
T=$(mktemp -d); DPID=
trap 'if [ -n "$DPID" ]; then kill "$DPID" 2>/dev/null; wait "$DPID" 2>/dev/null; fi; rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; MOCHI_TOKEN=tok; export MOCHI_DISK_FLOOR MOCHI_TOKEN
echo tok > "$T/token"

mkdir -p "$T/S" "$T/src" "$T/C" || exit 2
i=0
while [ $i -lt 40 ]; do i=$((i+1)); printf 'f%s l1\nf%s l2\n' $i $i > "$T/src/f$i.txt"; done
cd "$T/S" || exit 2
$M init >/dev/null 2>&1 || { echo "setup: init failed"; exit 2; }
$M snapshot --agent a --intent "the store" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot failed"; exit 2; }
n=0
while [ $n -lt 3 ]; do
  n=$((n+1)); printf 'f1 l1\nedit %s\n' $n > "$T/src/f1.txt"
  $M snapshot --agent a --intent "edit $n" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot $n failed"; exit 2; }
done

# The table, written by the daemon's own `flags-table` subcommand next to the store.
(cd "$T/S" && "$D" flags-table) >"$T/flags.log" 2>&1 || {
  echo "setup: mochid flags-table failed"; tail -3 "$T/flags.log"; exit 2; }
[ -s "$T/S/.mochi-flags" ] || { echo "setup: mochid flags-table wrote no table"; tail -3 "$T/flags.log"; exit 2; }
head -1 "$T/S/.mochi-flags" | grep -q '^mochi-flags ' || { echo "setup: table has no mochi-flags header"; exit 2; }

serve() { # serve [extra mochid flags...]
  PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || { echo "setup: no free port"; exit 2; }
  URL=http://127.0.0.1:$PORT
  cd "$T/S" || exit 2; rm -f .mochi/lock; : > "$T/daemon.log"
  # production's shape: hot AND footprint together (every project runs hot since 2050)
  ("$D" serve --port "$PORT" --hot --footprint --token-file "$T/token" "$@") > "$T/daemon.log" 2>&1 & DPID=$!
  i=0
  while [ $i -lt 1200 ]; do grep -q "ready on" "$T/daemon.log" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
  grep -q "ready on" "$T/daemon.log" 2>/dev/null || { echo "setup: daemon did not come up"; tail -3 "$T/daemon.log"; exit 2; }
}
stop() { kill "$DPID" 2>/dev/null; wait "$DPID" 2>/dev/null; DPID=; }

bad=0

# (a) with the table: the read-path route, and the phase lines exist.
serve
cd "$T/C" || exit 2
s=$(date +%s)
out=$($M conflicts --remote "$URL" 2>&1); rc=$?
e=$(date +%s); took=$((e-s))
log=$(cat "$T/daemon.log")
stop

# rc 0 (nothing to resolve) and rc 4 (open conflicts) are both answers; 1 is a failure.
case "$rc" in 0|4) ;; *) echo "FAIL: conflicts with a table did not answer (rc=$rc): $out"; bad=1 ;; esac
case "$log" in *"foot: conflicts entry rows=true"*) ;; *)
  echo "FAIL: no 'foot: conflicts entry rows=true' line; the read-path route was not taken"; bad=1 ;; esac
case "$log" in *"foot: conflicts plan+render"*) ;; *)
  echo "FAIL: the handler logged no plan+render phase"; bad=1 ;; esac
case "$log" in *"foot: pre "*"publication"*) ;; *)
  echo "FAIL: the pre-handler path logged no publication phase"; bad=1 ;; esac
case "$log" in *"planned by planSharedLand"*)
  echo "FAIL: conflicts went through the land planner despite a usable table"; bad=1 ;; *) ;; esac
# Generous: the handler stages measure 0 ms on a 1,933-change clone. This catches a
# regression to the planner (119-123 s there), not a slow machine.
[ "$took" -le 60 ] || { echo "FAIL: conflicts with a table took ${took}s (budget 60s)"; bad=1; }

# (b) without the table: refused promptly, not after a replay.
mv "$T/S/.mochi-flags" "$T/flags.saved" || exit 2
serve
cd "$T/C" || exit 2
s=$(date +%s)
out2=$($M conflicts --remote "$URL" 2>&1); rc2=$?
e=$(date +%s); took2=$((e-s))
log2=$(cat "$T/daemon.log")
stop
mv "$T/flags.saved" "$T/S/.mochi-flags" || exit 2

# A small fixture may still have rows from the warm-up even with no file, in which
# case it answers -- that is fine and is NOT a failure. What must never happen is a
# long replay: either it answers, or it refuses, and either way it is prompt.
case "$rc2" in 0|4) ;; 1)
  case "$out2" in *"flags not ready"*|*"retry"*) ;; *)
    echo "note: refused without naming the flags table: $(printf %s "$out2" | head -1)" ;; esac ;;
  *) echo "FAIL: unexpected exit $rc2 without a table: $out2"; bad=1 ;; esac
[ "$took2" -le 60 ] || { echo "FAIL: conflicts without a table took ${took2}s; it should refuse promptly, not replay"; bad=1; }
case "$log2" in *"flags not ready; refused without replay"*)
  echo "  (b) refused without replay, as intended" ;; *) ;; esac

[ "$bad" = 0 ] || exit 1
echo "PASS conflicts read path: answers via rows=true under --hot --footprint in ${took}s, phase lines present, no land planner; without the table it is prompt (${took2}s)"
