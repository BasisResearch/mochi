#!/bin/sh
# C31-R-child-phases: a planner request's FORKED CHILD must name its phases in the
# journal, and the parent must name the gates its `dispatch_ms` is made of.
#
# WHY THIS NEEDS PINNING. The plan runs in a child forked by `mochid_plan_child`,
# whose closure is pure (`Unit -> ByteArray`): no `logD`, no `/proc`, no clock. When
# the memory cap kills that child the shim returns status 5 with no bytes and no
# measurement -- `mochid_fork.c` reads the child's own `used` figure only AFTER the
# closure returns, which a killed child never does. So on the box a resolve refused
# at 14,000 MB reported `plan_ms=577528` and nothing whatever about where it went,
# while the parent's own `peak_mb=873` measured the wrong process ("parent RSS cannot
# measure child usage", `endJob`).
#
# `dbg_trace` is the one instrument the closure can carry. It is legal in pure code
# and writes to the stderr the child inherits, which is the daemon's journal. The
# child ends with `_exit`, which does NOT flush stdio, and the markers arrive anyway,
# so they are not sitting in a buffer a SIGKILL would discard -- which is what makes
# the LAST MARKER BEFORE A KILL name the phase that reached the cap.
#
# Each marker forces the phase before it through its own interpolation (`ok=`,
# `acts=`, `bytes=`), so their order is fixed by data dependency and not by `let`
# happening to be strict. An earlier split of this same function reported one phase's
# cost as the next one's for exactly that reason; this asserts the order.
#
# Usage: tools/fuzz/regress/child_plan_phases.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
R=$(cd "$(dirname "$0")/../../.." && pwd)
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] || { echo "setup: no mochi at $M"; exit 2; }
[ -x "$D" ] || { echo "setup: no mochid at $D"; exit 2; }
# A gate for an instrument cannot test a binary that does not carry it. Both the
# parent's `logD` lines and the child's `dbg_trace` markers are string literals in
# the executable, so this tells a tree built WITHOUT the change (a stale build
# cache, or a numbered checkout whose spec/Mochid.lean is conflicted) apart from a
# real regression -- the first reports `setup:` and exits 2, the second FAILs. On
# the box this gate once reported six assertion failures at once, including a
# missing PARENT line, which no amount of child-side stderr trouble can explain:
# the daemon simply had no instrument in it.
for lit in "child phase: begin kind=" "foot dispatch phase: head+guard"; do
  grep -qa "$lit" "$D" || {
    echo "setup: this mochid has no phase instrument in it (missing \"$lit\")."
    echo "setup: the binary was built from a tree without C31-R-child-phases --"
    echo "setup: a stale build cache, or a checkout whose spec/Mochid.lean is conflicted."
    exit 2; }
done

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

PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || { echo "setup: no free port"; exit 2; }
U=http://127.0.0.1:$PORT
rm -f .mochi/lock
# production's shape: hot AND footprint together
("$D" serve --port "$PORT" --hot --footprint --token-file "$T/token") > "$T/d.log" 2>&1 & DPID=$!
i=0
while [ $i -lt 1200 ]; do grep -q "ready on" "$T/d.log" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
grep -q "ready on" "$T/d.log" 2>/dev/null || { echo "setup: daemon did not come up"; tail -3 "$T/d.log"; exit 2; }

cd "$T/C" || exit 2
$M workspace new wphase --base head --remote "$U" >"$T/wsnew.log" 2>&1 \
  || { echo "setup: workspace new failed"; tail -2 "$T/wsnew.log"; exit 2; }
[ -d "$T/C/ws/wphase" ] || { echo "setup: no workspace directory"; exit 2; }
printf 'f2 l1\nlanded edit\n' > "$T/C/ws/wphase/f2.txt"
$M land --agent a --intent "phase probe" --remote "$U" wphase >"$T/land.log" 2>&1
rc=$?
log=$(cat "$T/d.log")
kill "$DPID" 2>/dev/null; wait "$DPID" 2>/dev/null; DPID=

bad=0
[ "$rc" = 0 ] || { echo "FAIL: the land did not answer (rc=$rc): $(tail -1 "$T/land.log")"; bad=1; }

# (a) every child phase is named, so a killed child names the phase it died in.
for m in "child phase: begin" "child phase: store read ok=true" \
         "child phase: planned acts=" "child phase: encoded bytes="; do
  case "$log" in *"$m"*) ;; *) echo "FAIL: the plan child logged no '$m'"; bad=1 ;; esac
done

# (b) IN ORDER. The markers are only meaningful if each one's phase really ran
# before it, which is what forcing inside the interpolation buys.
order=$(printf '%s\n' "$log" | grep -o "child phase: \(begin\|store read\|planned\|encoded\)" \
  | sed 's/child phase: //' | head -4 | tr '\n' ' ')
case "$order" in "begin store read planned encoded "*) ;; *)
  echo "FAIL: the child's phases are out of order: [$order]"; bad=1 ;; esac

# (c) the parent names what its dispatch span was spent on, so `dispatch_ms` is
# attributable. A resolve on the box spent 158,151 ms in it and said nothing.
case "$log" in *"foot dispatch phase: head+guard"*) ;; *)
  echo "FAIL: no 'foot dispatch phase: head+guard' line; dispatch_ms stays unattributed"; bad=1 ;; esac
case "$log" in *"dispatch total"*) ;; *)
  echo "FAIL: the dispatch span is not closed by a total"; bad=1 ;; esac

# (d) a land must NOT take the wsNew branch, which keeps `packet`'s `multi` route
# and is deliberately not decomposed: if a land stopped being decomposed, (a) would
# pass vacuously on some other request and this says so.
case "$log" in *"child phase: begin kind=agent:land"*) ;; *)
  echo "FAIL: the land's own child did not report phases"; bad=1 ;; esac

[ "$bad" = 0 ] || exit 1
echo "PASS child plan phases: the forked child names begin/store read/planned/encoded in order, and the parent names its dispatch gates"
