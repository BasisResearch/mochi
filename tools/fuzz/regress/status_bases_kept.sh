#!/bin/sh
# C31-R-status-nonhead-base (a): the daemon must keep the status basis a request
# actually asked for, so asking twice does not produce it twice.
#
# `FootRuntime.bases` kept the current basis and ONE predecessor
# (`BasisSharing.keep`), so a workspace parked at an old base was always the entry
# evicted by any status of another base, and every status of it reproduced its basis.
# On a 135 MB fixture that production cost 1.27 s per ask; on production's own store it
# is what spent two thirty-minute budgets on ws=bfix2.
#
# `--status-bases` (on Daemon, not on Mochi.Remote.Limits, which is a spec definition)
# sets how many to keep under the SAME byte cap `--status-basis-mb` already enforces,
# so this changes which bases are kept and never how many bytes. It defaults to 2,
# which `BasisSharing.keepN_two` proves is exactly the old `keep`, so an unset flag
# leaves production as it was.
#
# The test is an interleave, which is the only thing that distinguishes keeping one
# predecessor from keeping more. Keeping two means the fresh basis AND one predecessor,
# so A then B leaves A still cached -- it takes a THIRD base to evict it. So: ask for
# A, then B, then C, then A again. The daemon journals `status basis: base=N ...
# wall_ms=` ONLY when it produces one, so
#   --status-bases 2 (the old behaviour): C evicts A, and A is produced twice
#   --status-bases 4:                     A is still held, and produced once
# Both are checked, because a cache that silently stopped caching would also pass a
# one-sided test.
# Usage: tools/fuzz/regress/status_bases_kept.sh [MOCHI] [MOCHID]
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

mkdir -p "$T/S" "$T/src" || exit 2
i=0
while [ $i -lt 120 ]; do i=$((i+1)); printf 'f%s l1\nf%s l2\nf%s l3\n' $i $i $i > "$T/src/f$i.txt"; done
cd "$T/S" || exit 2
$M init >/dev/null 2>&1 || { echo "setup: init failed"; exit 2; }
$M snapshot --agent a --intent "the store" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot failed"; exit 2; }
n=0
while [ $n -lt 4 ]; do
  n=$((n+1)); printf 'f1 l1\nedit %s\nf1 l3\n' $n > "$T/src/f1.txt"
  $M snapshot --agent a --intent "edit $n" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot $n failed"; exit 2; }
done
HEAD=$($M log -n 1 2>/dev/null | awk '{print $1}')
case "$HEAD" in ''|*[!0-9]*) echo "setup: no head ($HEAD)"; exit 2 ;; esac
A=$((HEAD - 3)); Bb=$((HEAD - 2)); Cc=$((HEAD - 1))
[ "$A" -ge 1 ] && [ "$Cc" -ge 1 ] || { echo "setup: not enough landed changes"; exit 2; }

# how many times the daemon produced a basis for change $1, over an A,B,A interleave
produced_for_A() { # produced_for_A KEEP
  PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || { echo "setup: no free port"; exit 2; }
  URL=http://127.0.0.1:$PORT
  cd "$T/S" || exit 2; rm -f .mochi/lock; : > "$T/daemon.log"
  ("$D" serve --port "$PORT" --footprint --token-file "$T/token" --status-bases "$1") \
    > "$T/daemon.log" 2>&1 & DPID=$!
  i=0
  while [ $i -lt 1200 ]; do grep -q "ready on" "$T/daemon.log" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
  grep -q "ready on" "$T/daemon.log" 2>/dev/null || { echo "setup: daemon did not come up"; exit 2; }
  rm -rf "$T/C$1"; mkdir -p "$T/C$1"; cd "$T/C$1" || exit 2
  for w in wa wb wc; do
    base=$A; [ "$w" = wb ] && base=$Bb; [ "$w" = wc ] && base=$Cc
    $M workspace new "$w$1" --base "$base" --remote "$URL" >/dev/null 2>&1 \
      || { echo "setup: workspace $w$1 at $base failed"; exit 2; }
  done
  # the interleave: A, then B, then C -- which evicts A when only two are kept -- then A
  $M workspace status "wa$1" --remote "$URL" >/dev/null 2>&1 || { echo "setup: status A failed"; exit 2; }
  $M workspace status "wb$1" --remote "$URL" >/dev/null 2>&1 || { echo "setup: status B failed"; exit 2; }
  $M workspace status "wc$1" --remote "$URL" >/dev/null 2>&1 || { echo "setup: status C failed"; exit 2; }
  rm -f "$T/C$1/ws/wa$1/.mochi/status-basis" "$T/C$1/ws/wa$1/.mochi/status-tip"
  $M workspace status "wa$1" --remote "$URL" >/dev/null 2>&1 || { echo "setup: status A again failed"; exit 2; }
  c=$(grep -c "status basis: base=$A " "$T/daemon.log" 2>/dev/null; true)
  kill "$DPID" 2>/dev/null; wait "$DPID" 2>/dev/null; DPID=
  echo "${c:-0}"
}
two=$(produced_for_A 2) || exit 2
three=$(produced_for_A 4) || exit 2
case "$two$three" in *[!0-9]*) echo "setup: could not count productions ($two, $three)"; exit 2 ;; esac

echo "basis for change $A produced: $two times with --status-bases 2, $three times with 4"
bad=0
if [ "$three" -gt 1 ]; then
  echo "FAIL: with --status-bases 4 the base asked for was still reproduced ($three times)"; bad=1
fi
if [ "$three" -lt 1 ]; then
  echo "FAIL: with --status-bases 4 no basis was produced at all, so nothing was measured"; bad=1
fi
if [ "$two" -le 1 ]; then
  echo "FAIL: with --status-bases 2 the base was NOT reproduced ($two), so the interleave does not evict and this test proves nothing"; bad=1
fi
[ "$bad" = 0 ] && echo "ok: keeping four bases produces it once where keeping two produces it $two times"
exit $bad
