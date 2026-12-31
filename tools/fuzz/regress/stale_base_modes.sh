#!/bin/sh
# Main gained an executable after checkout. Neither refusal nor resubmission may lose it.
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
while [ $i -lt 12 ]; do i=$((i+1)); printf 'f%s l1\n' $i > "$T/src/f$i.txt"; done
printf '#!/bin/sh\necho base\n' > "$T/src/base_tool.sh"; chmod 755 "$T/src/base_tool.sh"
cd "$T/S" || exit 2
checked_store "$M" . "$T/src" || exit 2

PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || { echo "setup: no free port"; exit 2; }
U=http://127.0.0.1:$PORT
rm -f .mochi/lock
("$D" serve --port "$PORT" --token-file "$T/token") > "$T/d.log" 2>&1 & DPID=$!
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
stale_proposal "$M" "$T/S" wstale f1.txt --remote "$U" || exit 1
"$M" refresh wstale --remote "$U" || exit 1
"$M" land wstale --remote "$U" || exit 1
"$M" workspace new wcheck --base head --remote "$U" || exit 1
grep -q 'edited by the stale workspace' ws/wcheck/f1.txt || exit 1
test -x ws/wcheck/base_tool.sh && test -x ws/wcheck/later_tool.sh || exit 1
echo "stale_base_modes: pass"
