#!/bin/sh
# Regression: when the daemon cannot produce a status basis for a workspace's base
# change, nothing says so and nothing bounds what happens next. The client's compact
# route needs a basis for the base; `GET /api/cli/basis/N` answers 409 without one, so
# `postStatusRefs` returns none and the client falls back to the uncompacted /api/v1
# agent request -- and the full route, on `statusBasisInFoot`'s `.ok none`, falls
# THROUGH to a read of the base change's every live file key by key. That is the chain
# behind the two 1,801 s (30-minute cap) agent:status requests on ws=bfix2, and it is
# what board C31-R-status-nonhead-base option (c) refuses at once instead.
#
# THE FIXTURE p6c COULD NOT BUILD (and the reason this script exists). The item records:
# "A gate needs a fixture where the basis is unobtainable, and that is exactly what I
# failed to build" -- every conflict landed comes back `conflicted; resolved`, because a
# landing writes one side. A `merge-heads` change does not: it lands the join of two
# heads that both wrote one path, and that change's own view carries an OPEN conflict,
# with the sides under .mochi/conflicts. `viewFiles`/`basisRd` answer none for such a
# view, which is `.ok none`. Below, change 4 is that change.
#
# CONFIRMED ON PRODUCTION (host, 2026-12-26, vibux, head 2158, over the tailnet):
# `GET /api/cli/basis/N` answers 409 after 6.5-8.2 s for exactly the three changes on
# main's stranded line -- 2093 (the join of 2089/2090/2092), 2102 (the join of
# 2098/2099/2100/2101) and 2094 (the one change landed on top of 2093) -- and 200 with
# a 34-42 MB dictionary for every clean base tried (1500, 2092, 2100, 2101, 2103, 2104,
# 2105, 2157). Not one of the three logged a `status basis:` line, which is the signature
# the item names as decisive: statusBasisInFoot logs only on its success path. So `.ok
# none` does reach production, and ws=hostfix93 (base 2093) pays the fall-back on every
# read: `kind=agent:status ws=hostfix93 ms=16489 path=/api/v1 outcome=answered`.
#
# WHAT THE GATE ASSERTS is the route, not a duration, so it does not depend on the
# machine: two workspaces on one store, differing only in their base, one status each.
# The clean base is served by /api/cli/status; the conflicted base falls back to
# /api/v1 and is answered from the unbounded read. Either remedy clears it -- refusing
# at once, or making the base's basis obtainable -- so this does not prejudge which.
# Usage: tools/fuzz/regress/status_basis_unobtainable.sh [MOCHI] [MOCHID]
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
# a scratch store of its own: never a production remote, token, or disk floor
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; export MOCHI_DISK_FLOOR

mkdir -p "$T/S/src" "$T/Bu" || fail "mkdir"
# enough files that a view is not a special case, few enough that every read here is
# milliseconds: the defect this gate names is the route taken, not the time it takes.
i=0; while [ $i -lt 30 ]; do i=$((i+1)); printf 'f%s a\nf%s b\n' $i $i > "$T/S/src/f$i.txt"; done
printf 'def b():\n    return 2\n' > "$T/S/src/lib.py"
cd "$T/S" || fail "cd"
$M init >/dev/null 2>&1 || fail "init"
$M snapshot --agent setup --intent "the store" src >/dev/null 2>&1 || fail "seed snapshot"

# two heads that both wrote lib.py, then the join that carries their open conflict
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
$M conflicts >/dev/null 2>&1
[ $? = 4 ] || fail "the fixture's conflict is no longer open; it cannot make a basis unobtainable"

echo tok > "$T/token"; MOCHI_TOKEN=tok; export MOCHI_TOKEN
PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || fail "no free port"
URL=http://127.0.0.1:$PORT
# the production flags: provenance-verified hot planning over the mapped/foot path
("$D" serve --port "$PORT" --token-file "$T/token" --hot --footprint) > "$T/daemon.log" 2>&1 & SPID=$!
i=0; while [ $i -lt 600 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
grep -aq "ready on" "$T/daemon.log" 2>/dev/null || { echo "setup: the daemon did not come up"; tail -5 "$T/daemon.log"; exit 2; }

code_of() { curl -s -o "$T/body" -w '%{http_code}' --max-time 300 "$URL/api/cli/basis/$1"; }
CLEAN=$(code_of 1) || fail "the basis GET for the clean base failed"
BAD=$(code_of "$CONF") || fail "the basis GET for the conflicted base failed"
echo "GET /api/cli/basis/1 (a clean base) -> $CLEAN; /api/cli/basis/$CONF (the join's own change) -> $BAD"
[ "$CLEAN" = 200 ] || fail "the clean base has no basis either ($CLEAN); the fixture no longer isolates this"
[ "$BAD" = 409 ] || fail "the conflicted base now has a basis ($BAD); the fixture no longer reproduces"
grep -aq "status basis: base=1 " "$T/daemon.log" || fail "no 'status basis' line for the clean base"
! grep -aq "status basis: base=$CONF " "$T/daemon.log" || fail "the conflicted base logged a success line"
# Which of the four causes of `.ok none` it was. Before this line existed the question
# could only be answered by the ABSENCE of the success line above.
WHY=$(grep -a "status basis unobtainable for base=$CONF;" "$T/daemon.log" | tail -1)
[ -n "$WHY" ] || fail "the daemon did not say why base $CONF has no basis"
case "$WHY" in *reason=producer*) ;; *) fail "unexpected reason for base $CONF: $WHY" ;; esac
echo "ok: no basis for base $CONF, and the daemon names the cause:"
echo "  ${WHY#*; }"
# the cheap cause too, so the line is known not to be written only on the costly path
UNK=$(code_of 999999) || fail "the basis GET for an unknown change failed"
[ "$UNK" = 409 ] || fail "an unknown change answered $UNK, not 409"
grep -aq "status basis unobtainable for base=999999; reason=not-on-main" "$T/daemon.log" \
  || fail "an unknown change did not name its cause"
echo "ok: an unknown change names reason=not-on-main, and answers in milliseconds"

cd "$T/Bu" || fail "cd Bu"
$M workspace new res --base "$CONF" --remote "$URL" >/dev/null 2>&1 || fail "workspace at the conflicted base"
[ -n "$(ls ws/res/.mochi/conflicts/ 2>/dev/null)" ] || fail "no open conflict sides at base $CONF"
$M workspace new ok1 --base 1 --remote "$URL" >/dev/null 2>&1 || fail "workspace at the clean base"
: > "$T/daemon.log"
$M workspace status ok1 --remote "$URL" >/dev/null 2>&1 || fail "the clean-base status failed"
$M workspace status res --remote "$URL" >/dev/null 2>&1   # refuses once (c) lands; not a setup error
OKLINE=$(grep -a "kind=.*ws=ok1 " "$T/daemon.log" | tail -1)
RESLINE=$(grep -a "kind=agent:status ws=res " "$T/daemon.log" | tail -1)
echo "base 1 (clean):     ${OKLINE:-(the daemon recorded no request)}"
echo "base $CONF (no basis): ${RESLINE:-(the daemon recorded no request)}"
[ -n "$RESLINE" ] || fail "the daemon recorded no status request for the conflicted-base workspace"

case "$RESLINE" in *outcome=refused*)
  echo "ok: a status with no obtainable basis is refused at once, not read around"; exit 0 ;;
esac
case "$RESLINE" in *"path=/api/v1"*)
  echo "REPRODUCED: with no basis for base $CONF the client falls back to /api/v1, and the full"
  echo "  route answers it from the key-by-key read of every live file instead of refusing at"
  echo "  once -- the chain that spent two 30-minute read caps on ws=bfix2."
  echo "  (base 1, on the same store and the same command, went by $(echo "$OKLINE" | sed 's/.*path=//;s/ .*//').)"
  exit 1 ;;
esac
echo "ok: a status with no obtainable basis no longer falls back to /api/v1"
exit 0
