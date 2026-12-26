#!/bin/sh
# Gate for the negative half of the status basis cache (C31-R-status-nonhead-base).
#
# `statusBasisInFoot` keeps positive bases in `f.bases` and consults them with no
# generation check at all, so the daemon already relies on a numbered change's basis being
# immutable. The producer's own `none` is the same answer and was NOT remembered: every
# status of a workspace parked at such a base rebuilt the whole basis in the bounded child
# to be told nothing again -- 6.5-8.2 s idle and 14-26 s under load on production (vibux,
# head 2158, bases 2093/2094/2102), on every read, for ever.
#
# THE PREMISE IS CHECKED HERE TOO, not assumed. The remembered answer is only sound while
# a numbered change's view cannot change, so this gate also drives the one event that
# would flip it -- resolving the very conflict that makes the view unbuildable -- plus
# main moving and a cold daemon with the footprint deleted, and requires the answer to be
# the same each time. If someone makes a numbered change's view mutable, this fails.
# Usage: tools/fuzz/regress/status_basis_negative_memo.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
R=$(cd "$(dirname "$0")/../../.." && pwd)
M=${1:-$B/mochi}; D=${2:-$B/mochid}
fail() { echo "setup: $1"; exit 2; }
[ -x "$M" ] || fail "no mochi at $M"
[ -x "$D" ] || fail "no mochid at $D"
command -v python3 >/dev/null 2>&1 || fail "python3 is not on PATH"
command -v curl >/dev/null 2>&1 || fail "curl is not on PATH"
T=$(mktemp -d); SPID=
trap 'if [ -n "$SPID" ]; then kill "$SPID" 2>/dev/null; wait "$SPID" 2>/dev/null; fi; rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; export MOCHI_DISK_FLOOR

mkdir -p "$T/S/src" || fail "mkdir"
i=0; while [ $i -lt 30 ]; do i=$((i+1)); printf 'f%s a\nf%s b\n' $i $i > "$T/S/src/f$i.txt"; done
printf 'def b():\n    return 2\n' > "$T/S/src/lib.py"
cd "$T/S" || fail "cd"
$M init >/dev/null 2>&1 || fail "init"
$M snapshot --agent setup --intent "the store" src >/dev/null 2>&1 || fail "seed snapshot"
# two heads that both wrote lib.py, then the join that carries their open conflict: the
# only way to make a base whose view the producer cannot build (a landing writes one side)
$M workspace new alice --base head >/dev/null 2>&1 || fail "workspace alice"
$M workspace new bob --base head >/dev/null 2>&1 || fail "workspace bob"
sed -i 's/return 2/return 20/' ws/alice/lib.py || fail "edit alice"
sed -i 's/return 2/return 30/' ws/bob/lib.py || fail "edit bob"
echo lib.py > ws/bob/.mochi/reads
$M land --agent alice --intent "alice edits b" alice >/dev/null 2>&1 || fail "land alice"
$M land --agent bob --intent "bob edits b" bob >/dev/null 2>&1   # exit 3: conflicted
$M merge-heads --agent lead --intent "join the two heads" >/dev/null 2>&1 || fail "merge-heads"
CONF=$($M log -n 1 | awk '{print $1}')
case "$CONF" in ''|*[!0-9]*) fail "no head after merge-heads ($CONF)" ;; esac
FID=$($M conflicts 2>&1 | awk '/conflicted file/{print $1; exit}')
LID=$($M conflicts 2>&1 | awk '/flagged/{print $1; exit}')
[ -n "$FID" ] && [ -n "$LID" ] || fail "the fixture has no open conflict to resolve"

LOG=1
start_daemon() {
  PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || fail "no free port"
  URL=http://127.0.0.1:$PORT
  ("$D" serve --port "$PORT" --hot --footprint) > "$T/daemon.$LOG.log" 2>&1 & SPID=$!
  i=0; while [ $i -lt 600 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
  grep -aq "ready on" "$T/daemon.$LOG.log" 2>/dev/null || fail "the daemon did not come up"
}
stop_daemon() { kill "$SPID" 2>/dev/null; wait "$SPID" 2>/dev/null; SPID=; rm -f .mochi/lock; }
code_of() { curl -s -o /dev/null -w '%{http_code}' --max-time 300 "$URL/api/cli/basis/$1"; }
computed() { grep -ac "unobtainable for base=$1; reason=producer child=" "$T/daemon.$LOG.log"; }
remembered() { grep -ac "unobtainable for base=$1; reason=producer-memo" "$T/daemon.$LOG.log"; }

start_daemon
# Four asks, and count the CHILD BUILDS over all of them rather than per ask: the daemon
# warms the basis of each new head by itself (`status basis: warmed base=`), and in this
# fixture the join IS the head, so the first build is usually the warmer's, not an ask's.
CODES=
k=0; while [ $k -lt 4 ]; do k=$((k+1)); CODES="$CODES $(code_of "$CONF")"; done
BUILDS=$(computed "$CONF"); MEMOS=$(remembered "$CONF")
echo "base $CONF asked four times:$CODES; the producer ran $BUILDS time(s), $MEMOS answered from memory"
for c in $CODES; do [ "$c" = 409 ] || fail "the conflicted base answered $c, not 409 every time"; done
if [ "$BUILDS" -ge 4 ]; then
  echo "REPRODUCED: four asks for the same numbered change ran the producer $BUILDS times."
  echo "  The producer's own none is not remembered, so every status of a workspace parked at"
  echo "  such a base rebuilds the whole basis in the bounded child to be told nothing again"
  echo "  -- 6.5-8.2 s idle and 14-26 s under load on production, per read, for ever."
  exit 1
fi
[ "$BUILDS" = 1 ] || fail "expected exactly one child build for base $CONF, saw $BUILDS"
[ "$MEMOS" -ge 3 ] || fail "only $MEMOS of four asks were answered from memory"
echo "ok: one child build for this change, and every later ask answered from the remembered none"

# only the producer's none is remembered: 'not on main' a later join can change
U1=$(code_of 999999); U2=$(code_of 999999)
[ "$U1" = 409 ] && [ "$U2" = 409 ] || fail "an unknown change answered $U1/$U2, not 409"
[ "$(grep -ac 'unobtainable for base=999999; reason=not-on-main' "$T/daemon.$LOG.log")" = 2 ] \
  || fail "an unknown change was answered from the memo, or stopped naming not-on-main"
echo "ok: a change main does not carry is re-asked every time, never remembered"

# THE PREMISE. Resolve the conflict that makes the view unbuildable, move main on, and
# come back on a cold daemon: the answer the memo gave must still be the right one.
stop_daemon
$M workspace new res --base head >/dev/null 2>&1 || fail "workspace at the conflicted base"
printf 'def b():\n    return 50\n' > ws/res/lib.py
printf 'lib.py\n' > ws/res/.mochi/reads
$M resolve "$FID" "$LID" --workspace res >/dev/null 2>&1 || fail "resolve failed"
$M conflicts >/dev/null 2>&1 || fail "the conflict is still open after resolve"
k=0; while [ $k -lt 3 ]; do k=$((k+1)); echo "z$k" > "ws/res/z$k.txt"
  $M land --agent res --intent "more $k" res >/dev/null 2>&1 || fail "land $k"; done
HEAD=$($M log -n 1 | awk '{print $1}')
rm -rf .mochi/footprint
LOG=2
start_daemon
AFTER=$(code_of "$CONF"); CA=$(computed "$CONF")
echo "after resolving $FID, three more landings (head $HEAD) and a cold daemon: base $CONF -> $AFTER"
[ "$AFTER" = 409 ] || fail "PREMISE BROKEN: base $CONF answers $AFTER once its conflict is resolved, so a\
 remembered none would have been served stale; the memo must not be kept across that"
[ "$CA" -ge 1 ] || fail "the cold daemon did not recompute it ($CA producer runs)"
[ "$(code_of "$HEAD")" = 200 ] || fail "the store is unhealthy: its own head has no basis"
echo "ok: the premise holds -- resolving the conflict, main moving and a cold daemon all"
echo "  leave base $CONF unbuildable, so the remembered answer was never stale"
exit 0
