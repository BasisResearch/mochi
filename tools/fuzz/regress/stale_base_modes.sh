#!/bin/sh
# C31-R-stale-base-modes: a landing from a workspace whose base is BEHIND the head must not
# strip the executable bit from files the workspace never had.
#
# THE MECHANISM. `LandPreview.modeOpsRd` enumerates the HEAD's live files --
#   let tops := (A.head treePath).treeOps.toList
#   modeOpsFor tops t ((liveFiles tops t).filter fun x => !x.2.contains ".mochi") ms
# -- and looks each one up in `ms`, the modes table the client built by walking its workspace
# at its OWN BASE. A file that exists at head but not at that base is missing from `ms`, is
# therefore treated as a plain file, and produces a mode op setting it to `file`. Those ops
# are not discarded: they feed `landingModes` -> `modeStep` -> `modeChange`, so a landing
# that goes through the loaded planner records them and the executable bit is dropped.
#
# MEASURED on a clone of production's store (2103 head, workspace based at 2103 on a forked
# frontier): 14 mode ops, 13 of them `-> file`, five naming regression gates the workspace
# did not contain at all -- child_plan_phases.sh, conflicts_read_path.sh, cheap_lane.sh,
# child_flush.sh, regress_checkpoint.sh. Files that agreed between workspace and head
# (auto_lane.sh, workspace_gc.sh, base_green.sh) produced no op, which is the control.
#
# WHY IT HAS NOT BITTEN YET. The fast resolve path REFUSES whenever the mode ops are
# non-empty (`ResolveTabReply.checked`: `if !(modeOpsRd A inp).isEmpty then none`), which is
# also what makes a resolve on a conflicted head cost 153 s and about 10 GB in
# `reloadPlanHash`. And a landing from a workspace based AT the head has no missing files, so
# it produces no ops -- which is why 2109's resolve left all five gates `-rwxr-xr-x` on the
# deployed 2111 tree.
#
# WHAT THIS PINS. The conditions are: the request carries a modes table; the workspace's base
# is behind (or beside) the head; a file live at head is absent from that base; and its head
# kind is not `file`. This gate builds exactly that on a throwaway store.
#
# Usage: tools/fuzz/regress/stale_base_modes.sh [MOCHI] [MOCHID]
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
while [ $i -lt 12 ]; do i=$((i+1)); printf 'f%s l1\n' $i > "$T/src/f$i.txt"; done
printf '#!/bin/sh\necho base\n' > "$T/src/base_tool.sh"; chmod 755 "$T/src/base_tool.sh"
cd "$T/S" || exit 2
$M init >/dev/null 2>&1 || { echo "setup: init failed"; exit 2; }
$M snapshot --agent a --intent "the store" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot failed"; exit 2; }

PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || { echo "setup: no free port"; exit 2; }
U=http://127.0.0.1:$PORT
rm -f .mochi/lock
("$D" serve --port "$PORT" --hot --footprint --token-file "$T/token") > "$T/d.log" 2>&1 & DPID=$!
i=0
while [ $i -lt 1200 ]; do grep -q "ready on" "$T/d.log" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
grep -q "ready on" "$T/d.log" 2>/dev/null || { echo "setup: daemon did not come up"; tail -3 "$T/d.log"; exit 2; }

cd "$T/C" || exit 2
# (1) the workspace that will go stale, cut BEFORE the head advances
$M workspace new wstale --base head --remote "$U" >"$T/wsnew.stale" 2>&1 \
  || { echo "setup: workspace new wstale failed"; tail -2 "$T/wsnew.stale"; exit 2; }
[ -d "$T/C/ws/wstale" ] || { echo "setup: no wstale directory"; exit 2; }

# (2) a second workspace adds an EXECUTABLE file, advancing the head
$M workspace new wadd --base head --remote "$U" >"$T/wsnew.add" 2>&1 \
  || { echo "setup: workspace new wadd failed"; tail -2 "$T/wsnew.add"; exit 2; }
[ -d "$T/C/ws/wadd" ] || { echo "setup: no wadd directory"; exit 2; }
printf '#!/bin/sh\necho later\n' > "$T/C/ws/wadd/later_tool.sh"
chmod 755 "$T/C/ws/wadd/later_tool.sh"
$M land --agent b --intent "add an executable the stale workspace never saw" --remote "$U" wadd \
  >"$T/land.add" 2>&1 || { echo "setup: landing wadd failed"; tail -2 "$T/land.add"; exit 2; }

# the store must agree it is executable before we go on, or the gate proves nothing
$M workspace new wcheck0 --base head --remote "$U" >"$T/wsnew.c0" 2>&1
[ -x "$T/C/ws/wcheck0/later_tool.sh" ] || {
  echo "setup: later_tool.sh is not executable even before the stale landing; nothing to lose"
  ls -la "$T/C/ws/wcheck0/later_tool.sh" 2>&1 | head -1; exit 2; }

# (3) land from the STALE workspace, which has no later_tool.sh in its tree
printf 'edited by the stale workspace\n' >> "$T/C/ws/wstale/f1.txt"
$M land --agent a --intent "a landing from a base behind the head" --remote "$U" wstale \
  >"$T/land.stale" 2>&1
rc=$?
echo "  stale land rc=$rc -> $(grep -m1 'landed\|refused\|flags:' "$T/land.stale" | head -1)"
case "$rc" in 0|3) ;; *) echo "note: the stale landing exited $rc: $(tail -1 "$T/land.stale")" ;; esac

# (4) the bad write, if it happened, is visible in a fresh checkout of the new head
$M workspace new wcheck --base head --remote "$U" >"$T/wsnew.c1" 2>&1 \
  || { echo "setup: final checkout failed"; tail -2 "$T/wsnew.c1"; exit 2; }
bad=0
if [ ! -e "$T/C/ws/wcheck/later_tool.sh" ]; then
  echo "note: later_tool.sh is absent from the final checkout; cannot judge the mode"
else
  if [ ! -x "$T/C/ws/wcheck/later_tool.sh" ]; then
    echo "FAIL: a landing from a base behind the head stripped the executable bit from"
    echo "      later_tool.sh, a file that workspace never contained."
    ls -la "$T/C/ws/wcheck/later_tool.sh" | awk '{print "      now: "$1}'
    bad=1
  fi
fi
# base_tool.sh was in both trees and must be untouched either way
if [ -e "$T/C/ws/wcheck/base_tool.sh" ] && [ ! -x "$T/C/ws/wcheck/base_tool.sh" ]; then
  echo "FAIL: base_tool.sh lost its executable bit as well (it was in both trees)"; bad=1
fi
grep -o "mode op(s)[^]]*" "$T/d.log" 2>/dev/null | tail -1 | sed 's/^/  (journal: /;s/$/)/'

ls -la "$T/C/ws/wcheck/later_tool.sh" 2>/dev/null | awk "{print \"  final mode: \"\$1}"
[ "$bad" = 0 ] || exit 1
echo "PASS stale-base modes: a landing from a base behind the head left later_tool.sh executable"
