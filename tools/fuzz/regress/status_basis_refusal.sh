#!/bin/sh
# C31-R-status-nonhead-base (c): when the daemon cannot keep a status basis for a
# workspace's base change, `agent:status` must REFUSE at once instead of falling
# through to the whole-view read.
#
# The chain this covers is the one production took on ws=bfix2. A current client
# posts /api/cli/status after priming with GET /api/cli/basis/N; when that prime
# yields no basis (Main.lean's `postStatusRefs` returns none), the client falls back
# to the ordinary agent request on /api/v1 -- which is the path= in the two journal
# lines, ms=1801996 and ms=1801990. On that route the full handler used to turn
# `statusBasisInFoot`'s `.ok none` into a fall-through to the generic router, whose
# read of the base change's whole view cannot finish inside the read cap on a tree
# that big. So the request spent its entire budget and was refused anyway; refusing
# at the top gives up no answer that was ever going to arrive.
#
# `--status-basis-mb` (on Daemon, not on Mochi.Remote.Limits, which is a spec
# definition) makes that reachable with a small fixture: the cap defaults to the
# 96 MB constant that was written in the code before, so an unset flag is exactly the
# old behaviour, and `--status-basis-mb 0` makes even a 200-file basis too big to keep.
#
# Both halves are checked, because a refusal that fires when the basis DOES fit would
# be worse than the bug:
#   default cap -> status answers normally
#   cap 0       -> status is refused, promptly, with 409 and advice naming the remedy
# Usage: tools/fuzz/regress/status_basis_refusal.sh [MOCHI] [MOCHID]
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
while [ $i -lt 200 ]; do i=$((i+1)); printf 'f%s l1\nf%s l2\nf%s l3\n' $i $i $i > "$T/src/f$i.txt"; done
cd "$T/S" || exit 2
$M init >/dev/null 2>&1 || { echo "setup: init failed"; exit 2; }
$M snapshot --agent a --intent "the store" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot failed"; exit 2; }
n=0
while [ $n -lt 3 ]; do
  n=$((n+1)); printf 'f1 l1\nedit %s\nf1 l3\n' $n > "$T/src/f1.txt"
  $M snapshot --agent a --intent "edit $n" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot $n failed"; exit 2; }
done

serve() { # serve [--status-basis-mb N ...]
  PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || { echo "setup: no free port"; exit 2; }
  URL=http://127.0.0.1:$PORT
  cd "$T/S" || exit 2; rm -f .mochi/lock; : > "$T/daemon.log"
  ("$D" serve --port "$PORT" --footprint --token-file "$T/token" "$@") > "$T/daemon.log" 2>&1 & DPID=$!
  i=0
  while [ $i -lt 1200 ]; do grep -q "ready on" "$T/daemon.log" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
  grep -q "ready on" "$T/daemon.log" 2>/dev/null || { echo "setup: daemon did not come up"; tail -3 "$T/daemon.log"; exit 2; }
}
stop() { kill "$DPID" 2>/dev/null; wait "$DPID" 2>/dev/null; DPID=; }

# 1. the basis fits: status answers, as it always has
serve
cd "$T/C" || exit 2
$M workspace new v --base 1 --remote "$URL" >/dev/null 2>&1 || { echo "setup: workspace new failed"; exit 2; }
ok=$($M workspace status v --remote "$URL" 2>&1); okrc=$?
stop
case "$ok" in *"no edits on change 1"*) ;; *)
  echo "setup: status with the default cap did not answer: $ok"; exit 2 ;;
esac

# 2. the basis cannot be kept: the client falls back to /api/v1 and must be refused
serve --status-basis-mb 0
rm -f "$T/C/ws/v/.mochi/status-basis" "$T/C/ws/v/.mochi/status-tip"
cd "$T/C" || exit 2
s=$(date +%s%N)
out=$(timeout 120 $M workspace status v --remote "$URL" 2>&1); rc=$?
e=$(date +%s%N); ms=$(( (e - s) / 1000000 ))
took=$(grep -c 'no status basis for base=' "$T/daemon.log" 2>/dev/null; true)
refused=$(grep -c 'kind=agent:status .*outcome=refused' "$T/daemon.log" 2>/dev/null; true)
took=${took:-0}; refused=${refused:-0}
stop

echo "default cap: answered, exit $okrc; --status-basis-mb 0: exit $rc in ${ms} ms"
echo "  reply: $(printf %s "$out" | head -1 | cut -c1-150)"
bad=0
if [ "$rc" = 0 ]; then
  echo "FAIL: a status whose basis cannot be kept was answered, not refused"; bad=1
fi
case "$out" in *"no status basis for change 1"*) ;; *)
  echo "FAIL: the refusal does not name the base or the remedy: $out"; bad=1 ;;
esac
case "$out" in *"--status-basis-mb"*) ;; *)
  echo "FAIL: the refusal does not name the cap an operator would raise: $out"; bad=1 ;;
esac
[ "$took" -ge 1 ] || { echo "FAIL: the daemon did not journal the refusal"; bad=1; }
[ "$refused" -ge 1 ] || { echo "FAIL: the request was not journalled outcome=refused"; bad=1; }
# it must be prompt: the whole point is not spending the read budget
if [ "$ms" -ge 30000 ]; then
  echo "FAIL: the refusal took ${ms} ms, so it is not refusing before the read"; bad=1
fi
[ "$bad" = 0 ] && echo "ok: the basis fits -> answered; it cannot be kept -> refused in ${ms} ms with the remedy"
exit $bad
