#!/bin/sh
# Regression: `workspace status` is fast only when the workspace's base change is the
# one the mapped tables name -- in practice head. A base ONE change behind head costs
# the same as one nine hundred behind, because `statusKeyB` then reads the base
# change's every live file key by key (`readFilesKeyB`: a `readSnap` and a flatten per
# file, with `keyReads` decoding that key's writer objects through a one-entry object
# cache). spec/Mochi/Foot/FlatStore.lean measures that shape itself: "2,423 of them on
# a clone of today's production, which is its 33 minutes". The three faster paths are
# each keyed on the base change -- `statusTabB` needs the flat table to name it,
# `statusRowsB` needs rows for it, `SavedBasis.basis` needs saved rows for it -- so a
# workspace left behind head gets none of them (board C31-R-status-nonhead-base).
#
# WHAT THIS DOES AND DOES NOT MEASURE (p6c, corrected after trying to fix it): this is
# the ONE-SHOT `mochi --mapped` client, which builds its reader with a one-entry object
# cache (Foot/ClientPlan.lean). A live mapped daemon holds the basis cache, the saved
# rows, the flat table and the shared key caches instead, and answers every shape I could
# build -- base at head, 1, 3 and 200 behind, 60 writers per key -- in 47-74 ms. So the
# cliff below is a real client-side defect, but it is NOT the production incident on
# ws=bfix2 (two agent:status requests, ms=1801996 and ms=1801990, path=/api/v1), whose
# chain is a current client falling back to /api/v1 when GET /api/cli/basis/N yields no
# basis, and the full route then falling through to an unbounded read. That is tracked on
# the same board item; do not read a pass here as evidence about it.
#
# WHY THIS SCRIPT EXISTS: tools/remote/full_footprint_bench.py is what benches
# agent:status, and it only ever makes workspaces with `--base head`, so every
# measurement of this request family has been of the one case that is fast. Nothing
# else drove a non-head base, which is how this reached production.
#
# It measures a RATIO of two runs of the same command on the same store and the same
# files, differing only in the base, so it does not depend on the machine's speed.
# Fixing any of C31-R-status-nonhead-base's options collapses the ratio to about 1,
# this exits 0, and run_all.sh then reports the XPASS so the known-failing.tsv entry
# is removed in the landing that fixes it.
# Usage: tools/fuzz/regress/status_nonhead_base.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
R=$(cd "$(dirname "$0")/../../.." && pwd)
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] || { echo "setup: no mochi at $M"; exit 2; }
[ -x "$D" ] || { echo "setup: no mochid at $D"; exit 2; }
T=$(mktemp -d); DPID=
trap 'if [ -n "$DPID" ]; then kill "$DPID" 2>/dev/null; wait "$DPID" 2>/dev/null; fi; rm -rf "$T"' EXIT
# a scratch store of its own: never a production remote, token, or disk floor
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; export MOCHI_DISK_FLOOR

# Live file COUNT is the variable (the per-key reads are superlinear in it); the number
# of changes is not, so four is enough to have a landed head-1. 1,000 files puts the
# non-head read at about 3 s here against 74 ms at head, well clear of both bounds below.
FILES=1000
mkdir -p "$T/S" "$T/src" || exit 2
i=0
while [ $i -lt $FILES ]; do
  i=$((i+1)); printf 'f%s l1\nf%s l2\nf%s l3\n' $i $i $i > "$T/src/f$i.txt"
done
cd "$T/S" || exit 2
$M init >/dev/null 2>&1 || { echo "setup: init failed"; exit 2; }
$M snapshot --agent a --intent "the store" "$T/src" >/dev/null 2>&1 || { echo "setup: first snapshot failed"; exit 2; }
n=0
while [ $n -lt 3 ]; do
  n=$((n+1)); printf 'f1 l1\nedit %s\nf1 l3\n' $n > "$T/src/f1.txt"
  $M snapshot --agent a --intent "edit $n" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot $n failed"; exit 2; }
done
HEAD=$($M log -n 1 2>/dev/null | awk '{print $1}')
case "$HEAD" in ''|*[!0-9]*) echo "setup: no head change ($HEAD)"; exit 2 ;; esac
BACK=$((HEAD - 1))
[ "$BACK" -ge 1 ] || { echo "setup: head $HEAD has no landed predecessor"; exit 2; }

# Production serves this store through a mapped daemon, which has already written
# .mochi/footprint. Do the same once here, so what is timed below is the read and not
# the one-off table build (which a cold client pays instead, and which is not what
# bfix2 was doing: its daemon had been up for days).
# C27-R-daemon-crash-flake: ask the kernel for a free port rather than guessing one.
PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || { echo "setup: no free port"; exit 2; }
("$D" serve --port "$PORT" --footprint) > "$T/daemon.log" 2>&1 & DPID=$!
i=0
while [ $i -lt 1200 ]; do grep -q "ready on" "$T/daemon.log" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
grep -q "ready on" "$T/daemon.log" 2>/dev/null || { echo "setup: the mapped daemon did not come up"; tail -5 "$T/daemon.log"; exit 2; }
kill "$DPID" 2>/dev/null; wait "$DPID" 2>/dev/null; DPID=; rm -f .mochi/lock
[ -s .mochi/footprint/text-index ] || { echo "setup: the daemon left no footprint text index"; exit 2; }

# ms of one `workspace status --mapped`. The mapped answer must also be the loaded
# one: a fast wrong answer would not be a fix, so the gate checks the answer too.
ms_of() { # ms_of WS
  s=$(date +%s%N)
  $M workspace status "$1" --mapped > "$T/$1.mapped" 2>&1 || { echo "setup: mapped status $1 failed"; exit 2; }
  e=$(date +%s%N)
  $M --no-mapped workspace status "$1" > "$T/$1.loaded" 2>&1 || { echo "setup: loaded status $1 failed"; exit 2; }
  cmp -s "$T/$1.mapped" "$T/$1.loaded" || { echo "setup: mapped and loaded status of $1 differ"; exit 2; }
  echo $(( (e - s) / 1000000 ))
}
$M workspace new at_head --base "$HEAD" >/dev/null 2>&1 || { echo "setup: workspace at $HEAD failed"; exit 2; }
$M workspace new one_back --base "$BACK" >/dev/null 2>&1 || { echo "setup: workspace at $BACK failed"; exit 2; }
FAST=$(ms_of at_head) || exit 2
SLOW=$(ms_of one_back) || exit 2
case "$FAST$SLOW" in *[!0-9]*) echo "setup: timing failed ($FAST, $SLOW)"; exit 2 ;; esac

echo "$FILES live files: base=$HEAD (head) ${FAST} ms, base=$BACK (one change back) ${SLOW} ms"
# The ratio is the measurement; the 300 ms floor only keeps both numbers out of the
# noise on a very fast machine. Measured here: 42x at 1,000 files, 139x at 2,000.
if [ "$SLOW" -ge 300 ] && { [ "$FAST" = 0 ] || [ $((SLOW / FAST)) -ge 8 ]; }; then
  if [ "$FAST" = 0 ]; then
    echo "REPRODUCED: a base one change behind head costs $SLOW ms where a base at head is under a millisecond"
  else
    echo "REPRODUCED: a base one change behind head costs $((SLOW / FAST))x a base at head"
    echo "  ($SLOW ms against $FAST ms, same store, same $FILES files, same command)"
  fi
  exit 1
fi
echo "ok: a non-head base costs about what a base at head costs"
exit 0
