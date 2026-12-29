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
$M conflicts --json > "$T/report" || fail "listing conflicts"
python3 - "$T/report" <<'CHECK' || fail "the fixture needs an open file conflict on lib.py"
import json, sys
with open(sys.argv[1]) as f:
    report = json.load(f)
if not any(i["kind"] == "file" and i["open"] and i["path"] == "lib.py" for i in report["items"]):
    sys.exit(1)
CHECK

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

# (c) IS BOUNDED, NOT OUTRIGHT, so what follows asserts both of its directions rather
# than "refused" alone. Refusing every no-basis status was the item's original (c), and
# host measured its premise false on 2026-12-26: the fall-back answers CORRECTLY in
# 12-20 s on this store, so refusing at once would turn a slow-but-working read into a
# refusal for every join-based workspace. What cannot work is a read that does not fit
# its budget -- past `readSoftMs` the client already has its 503, nothing computed after
# it can be delivered, and the read holds a reading slot until `readHardMs`, where the
# watchdog EXITS the daemon. So: it is answered when the budget fits it, and refused when
# it does not. Neither assertion below depends on how long the read takes, which is what
# keeps this fixture machine-independent.
case "$RESLINE" in *outcome=refused*)
  fail "with the default budget the no-basis status was refused; bounded (c) must still
  answer a read that fits, or every join-based workspace loses its status" ;;
esac
case "$RESLINE" in *"path=/api/v1"*) ;; *)
  echo "ok: a status with no obtainable basis no longer falls back to /api/v1"; exit 0 ;;
esac
echo "ok: with the whole budget, the no-basis read still answers (bounded (c) keeps it)"

# the same request with NO budget to read in. `readSoftMs=0` leaves `min readSoftMs
# (remaining ...)` at 0, which is the one case the route can decide before reading:
# refuse at once, naming the base, rather than start a read whose answer cannot be
# delivered. Deterministic -- it does not depend on the read being slow.
restart() { # restart EXTRA-FLAGS...
  kill "$SPID" 2>/dev/null; wait "$SPID" 2>/dev/null; SPID=
  # wait for the old daemon to stop answering FIRST: poll the port and the dying one
  # answers, so readiness passes before the new daemon has bound anything
  i=0
  while [ $i -lt 600 ] && curl -s -o /dev/null --max-time 1 "$URL/api" 2>/dev/null; do i=$((i+1)); sleep 0.1; done
  : > "$T/daemon.log"
  # from the STORE, not whatever directory the caller is in by now
  (cd "$T/S" && exec "$D" serve --port "$PORT" --token-file "$T/token" --hot --footprint "$@") >> "$T/daemon.log" 2>&1 & SPID=$!
  # and wait on the LOG, not the port, for the same reason
  i=0
  while [ $i -lt 600 ]; do grep -aq "ready on" "$T/daemon.log" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
  grep -aq "ready on" "$T/daemon.log" 2>/dev/null || { echo "setup: the daemon did not come up with $*"; tail -5 "$T/daemon.log"; exit 2; }
}
restart --read-soft-ms 0
$M workspace status res --remote "$URL" >/dev/null 2>&1   # refused: that is the point
NOBUDGET=$(grep -a "kind=agent:status ws=res " "$T/daemon.log" | tail -1)
echo "no budget:          ${NOBUDGET:-(the daemon recorded no request)}"
[ -n "$NOBUDGET" ] || fail "the daemon recorded no status request with --read-soft-ms 0"
case "$NOBUDGET" in *outcome=refused*) ;; *)
  echo "REPRODUCED: with no budget left to read it in, the no-basis status was not refused;"
  echo "  it was served from the key-by-key read of every live file, which is the chain that"
  echo "  spent two 30-minute read caps on ws=bfix2 and can end in the hard-cap daemon exit."
  exit 1 ;;
esac
grep -aq "no status basis for base=$CONF; refused rather than read the whole view" "$T/daemon.log" \
  || fail "the refusal did not name the base it was for"
echo "ok: with no budget to read it in, the status is refused at once and names base $CONF"

# A base whose read did NOT fit is refused from then on, which is what stops a parked
# workspace paying for the same unfinishable read on every status (ws=bfix2 paid it
# twice at 1,801 s). One millisecond cannot fit a child spawn, so the first read here
# does not fit and the second is decided without reading at all.
restart --read-soft-ms 1
$M workspace status res --remote "$URL" >/dev/null 2>&1
FIRST=$(grep -a "kind=agent:status ws=res " "$T/daemon.log" | tail -1)
$M workspace status res --remote "$URL" >/dev/null 2>&1
SECOND=$(grep -a "kind=agent:status ws=res " "$T/daemon.log" | tail -1)
echo "1 ms budget, first: ${FIRST:-(none)}"
echo "1 ms budget, again: ${SECOND:-(none)}"
case "$FIRST$SECOND" in *outcome=refused*) ;; *)
  fail "a read that cannot fit its budget was journalled as answered; that is how these
  reads looked fine in the journal while costing 1,801 s each" ;;
esac
grep -aq "did not fit its budget of" "$T/daemon.log" \
  || fail "the daemon did not record that the read missed its budget"
case "$SECOND" in *outcome=refused*) ;; *)
  fail "the second status of a base whose read did not fit was not refused at once; the
  memo that makes a parked workspace stop paying for it is not holding" ;;
esac
echo "ok: a base whose read did not fit is refused at once on the next status"
exit 0
