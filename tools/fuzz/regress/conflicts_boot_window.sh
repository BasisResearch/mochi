#!/bin/sh
# C31-R-conflicts-boot-window: `mochi conflicts` must never fall through to the land planner
# because the rows warmup has not finished yet.
#
# WHAT THIS PINS. The initial publication calls `rowsFoot` with recovery OFF (`!initial`), so
# a freshly booted daemon has `P.rows = none` and only `warmRowsFoot` fills it. Measured on a
# clone of production's own store (2,110 landings): the warmup installs at 14.7-16.5 s
# (`flags table: warmup gen=0 installed=true landings=2110`), and a conflicts request that
# arrives INSIDE that window used to fall through to the land planner, where it ran past 570 s
# in a child at 3.2 GB and never answered -- which is the 503 production returns. The handler
# now waits, bounded, for the warmup instead. Measured on the same store, asking immediately
# after `ready on`: `conflicts entry rows=false`, then `conflicts waited 16505 ms for the rows
# warmup; rows=true`, answered in 29,920 ms with the right conflict and ZERO planner lines.
#
# The wait is bounded so a daemon whose warmup FAILED refuses promptly rather than hanging,
# and the journal says which happened. On a fixture this small the warmup usually wins the
# race, so the assertion is the invariant and not the timing: conflicts answers, and it never
# reaches the planner. Both halves matter -- a conflicts that answered via the planner would
# pass a weaker test while still costing minutes on a real store.
#
# Usage: tools/fuzz/regress/conflicts_boot_window.sh [MOCHI] [MOCHID]
. "$(dirname "$0")/../checked_store.sh"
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
while [ $i -lt 24 ]; do i=$((i+1)); printf 'f%s l1\nf%s l2\n' $i $i > "$T/src/f$i.txt"; done
cd "$T/S" || exit 2
checked_store "$M" . "$T/src" || exit 2
"$M" workspace new writer --base head >/dev/null || exit 2
n=0
while [ $n -lt 4 ]; do
  n=$((n+1)); printf 'f1 l1\nedit %s\n' $n > ws/writer/f1.txt
  "$M" land --agent a --intent "edit $n" writer >/dev/null || exit 2
done
# no .mochi-flags: the daemon must reach its rows through the warmup, as a fresh boot does
rm -f "$T/S/.mochi-flags"

PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || { echo "setup: no free port"; exit 2; }
U=http://127.0.0.1:$PORT
rm -f .mochi/lock
("$D" serve --port "$PORT" --token-file "$T/token") > "$T/d.log" 2>&1 & DPID=$!
i=0
while [ $i -lt 1200 ]; do grep -q "ready on" "$T/d.log" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
grep -q "ready on" "$T/d.log" 2>/dev/null || { echo "setup: daemon did not come up"; tail -3 "$T/d.log"; exit 2; }

# immediately: race the warmup on purpose
cd "$T/C" || exit 2
out=$($M conflicts --remote "$U" 2>&1); rc=$?
log=$(cat "$T/d.log")

bad=0
# (a) it answers. rc 0 (nothing open) and rc 4 (open items) are both answers.
case "$rc" in 0|4) ;; *)
  echo "FAIL: conflicts did not answer during the warmup window (rc=$rc): $(printf %s "$out" | head -1)"; bad=1 ;; esac

# (b) it never reaches the land planner. This is the whole point: the planner does not
#     answer this request on a real store, it only takes minutes to fail.
case "$log" in *"falls through to the planner"*)
  echo "FAIL: conflicts fell through to the land planner instead of waiting for the rows"; bad=1 ;; *) ;; esac
case "$log" in *"conflicts planned by planSharedLand"*)
  echo "FAIL: conflicts was planned by planSharedLand"; bad=1 ;; *) ;; esac

# (c) the handler recorded its decision either way, so a regression is diagnosable
case "$log" in *"foot: conflicts entry rows="*) ;; *)
  echo "FAIL: no 'foot: conflicts entry rows=' line; the handler logged nothing"; bad=1 ;; esac

# (d) if it DID enter before the warmup, it must have waited and then got the rows
case "$log" in *"conflicts entry rows=false"*)
  case "$log" in *"conflicts waited "*"rows=true"*)
      echo "  (raced the warmup and waited for it, as intended)" ;;
    *) echo "FAIL: entered with rows=false but never waited for the warmup"; bad=1 ;; esac ;;
  *) echo "  (the warmup won the race on this fixture; the invariant still holds)" ;;
esac

[ "$bad" = 0 ] || exit 1
echo "PASS conflicts boot window: answered without reaching the land planner (rc=$rc)"
