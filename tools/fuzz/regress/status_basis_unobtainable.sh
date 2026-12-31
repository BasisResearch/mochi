#!/bin/sh
# Use an absent base for the no-basis status route. A refused proposal creates no revision.
. "$(dirname "$0")/../checked_store.sh"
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
checked_store "$M" . src || exit 2

$M workspace new alice --base head >/dev/null 2>&1 || fail "workspace alice"
$M workspace new bob --base head >/dev/null 2>&1 || fail "workspace bob"
sed -i 's/return 2/return 20/' ws/alice/lib.py || fail "edit alice"
sed -i 's/return 2/return 30/' ws/bob/lib.py || fail "edit bob"
echo lib.py > ws/bob/.mochi/reads
$M land --agent alice --intent "alice edits b" alice >/dev/null 2>&1 || fail "land alice"
stale_proposal "$M" . bob lib.py || fail "bob was not refused"
CONF=3
echo tok > "$T/token"; MOCHI_TOKEN=tok; export MOCHI_TOKEN
PORT=$(python3 "$R/tools/remote/free_port.py" 2>/dev/null) || fail "no free port"
URL=http://127.0.0.1:$PORT
# the production flags: provenance-verified hot planning
("$D" serve --port "$PORT" --token-file "$T/token") > "$T/daemon.log" 2>&1 & SPID=$!
i=0; while [ $i -lt 600 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
grep -aq "ready on" "$T/daemon.log" 2>/dev/null || { echo "setup: the daemon did not come up"; tail -5 "$T/daemon.log"; exit 2; }

code_of() { curl -s -o "$T/body" -w '%{http_code}' --max-time 300 "$URL/api/cli/basis/$1"; }
CLEAN=$(code_of 1) || fail "the basis GET for the clean base failed"
BAD=$(code_of "$CONF") || fail "the basis GET for the unpublished base failed"
echo "GET /api/cli/basis/1 (a clean base) -> $CLEAN; /api/cli/basis/$CONF (unpublished) -> $BAD"
[ "$CLEAN" = 200 ] || fail "the clean base has no basis either ($CLEAN); the fixture no longer isolates this"
[ "$BAD" = 409 ] || fail "the unpublished base now has a basis ($BAD); the fixture no longer reproduces"
grep -aq "status basis: base=1 " "$T/daemon.log" || fail "no 'status basis' line for the clean base"
! grep -aq "status basis: base=$CONF " "$T/daemon.log" || fail "the unpublished base logged a success line"
# Which of the four causes of `.ok none` it was. Before this line existed the question
# could only be answered by the ABSENCE of the success line above.
WHY=$(grep -a "status basis unobtainable for base=$CONF;" "$T/daemon.log" | tail -1)
[ -n "$WHY" ] || fail "the daemon did not say why base $CONF has no basis"
case "$WHY" in *reason=not-on-main*) ;; *) fail "unexpected reason for base $CONF: $WHY" ;; esac
echo "ok: no basis for base $CONF, and the daemon names the cause:"
echo "  ${WHY#*; }"
# the cheap cause too, so the line is known not to be written only on the costly path
UNK=$(code_of 999999) || fail "the basis GET for an unknown change failed"
[ "$UNK" = 409 ] || fail "an unknown change answered $UNK, not 409"
grep -aq "status basis unobtainable for base=999999; reason=not-on-main" "$T/daemon.log" \
  || fail "an unknown change did not name its cause"
echo "ok: an unknown change names reason=not-on-main, and answers in milliseconds"

cd "$T/Bu" || fail "cd Bu"
$M workspace new res --base 1 --remote "$URL" >/dev/null 2>&1 || fail "workspace res"
echo "$CONF" >ws/res/.mochi/base
$M workspace new ok1 --base 1 --remote "$URL" >/dev/null 2>&1 || fail "workspace at the clean base"
rm -f ws/res/.mochi/status-basis
store() { cksum "$T/S/.mochi/objects" "$T/S/.mochi/log"; }
BEFORE=$(store)
bad() { echo "REPRODUCED: $1"; exit 1; }
# status WS: run it without a saved basis; $out, $rc and the daemon's line for it
status() {
  rm -f "ws/$1/.mochi/status-basis"; : > "$T/daemon.log"
  out=$($M workspace status "$1" --json --remote "$URL" 2>&1); rc=$?
  LINE=$(grep -a "kind=agent:status ws=$1 " "$T/daemon.log" | grep -a outcome= | tail -1)
}
# An unpublished base is named, whatever the budget: no whole view is read to say so.
unpublished() {
  status res
  [ "$rc" = 1 ] || bad "status on unpublished base $CONF exited $rc: $out"
  case "$out" in *"change $CONF has not landed"*) ;; *) bad "status did not name base $CONF: $out" ;; esac
}
unpublished
status ok1
[ "$rc" = 0 ] || fail "the clean-base status failed: $out"
echo "ok: with the whole budget, base 1 answers and base $CONF is refused by name"

# The same requests with NO budget to read in. The status that has to read is refused, and
# is journalled as refused: a read past its budget cannot be delivered, and one that keeps
# running holds a reading slot until `readHardMs`, where the watchdog EXITS the daemon.
# Deterministic: it does not depend on the read being slow.
kill "$SPID" 2>/dev/null; wait "$SPID" 2>/dev/null; SPID=
: > "$T/daemon.log"
(cd "$T/S" && exec "$D" serve --port "$PORT" --token-file "$T/token" --read-soft-ms 0) >> "$T/daemon.log" 2>&1 & SPID=$!
# wait on the LOG, not the port: the dying daemon could still answer there
i=0; while [ $i -lt 600 ]; do grep -aq "ready on" "$T/daemon.log" && break; i=$((i+1)); sleep 0.1; done
grep -aq "ready on" "$T/daemon.log" || fail "the daemon did not come up with no read budget"
unpublished
for again in 1 2; do
  status ok1
  echo "no budget: ${LINE:-(the daemon recorded no request)}"
  [ "$rc" = 1 ] || bad "with no budget left to read it in, the status was answered: $out"
  case "$LINE" in *outcome=refused*) ;; *) bad "a read that cannot fit its budget was not journalled as refused" ;; esac
  case "$out" in *"the read took too long"*) ;; *) bad "the refusal does not say why: $out" ;; esac
done
kill -0 "$SPID" 2>/dev/null || bad "the daemon exited over a read with no budget"
[ "$BEFORE" = "$(store)" ] || bad "a status wrote to the store"
echo "ok: with no budget to read it in, a status is refused at once and says so"
exit 0
