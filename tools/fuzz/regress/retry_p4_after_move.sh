#!/bin/sh
# C27-R-retry-trap: is a P4-rewritten landing still recognised when its retry happens
# AFTER main has moved again?
#
# retry_test.sh covers a P4 landing retried at once (local and remote), and it covers
# others landing between a landing and its retry -- but never both: its two P4 cases
# use hook=nohook. Both production incidents are the combination: the landing was over
# a Lean file (so P4 is in play), and more landings arrived before the retry.
#
# Remote, through mochid, because that is where the incidents happened, and the daemon's
# journal is asserted to have logged a land request for EACH attempt -- the check whose
# absence made p6c's earlier harnesses meaningless (they proved only that one attempt
# ever reached the daemon).
# Usage: tools/fuzz/regress/retry_p4_after_move.sh [MOCHI] [MOCHID]
set -u
R=$(cd "$(dirname -- "$0")/../../.." && pwd); B=$R/spec/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); PID=
trap '[ -n "$PID" ] && kill $PID 2>/dev/null; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
cd "$T" || exit 1
export MOCHI_DISK_FLOOR=0
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_MAPPED MOCHI_FOOTPRINT

p4proof() { python3 - "$1" "$2" "$3" <<'PY'
import sys
f, who, ts = sys.argv[1], sys.argv[2], sys.argv[3].split(",")
t = open(f).read()
for i in ts:
    t = t.replace("theorem t%s : %s = %s := by\n  sorry" % (i, i, i),
                  "theorem t%s : %s = %s := by\n  exact rfl -- %s" % (i, i, i, who))
if who != "p1":
    t = t.replace("\nend D\n", "\ntheorem t2 : 2 = 2 := rfl\n\nend D\n")
open(f, "w").write(t)
PY
}

mkdir P psrc
printf 'namespace D\n\ntheorem t0 : 0 = 0 := by\n  sorry\n\ntheorem t1 : 1 = 1 := by\n  sorry\n\nend D\n' > psrc/D.lean
printf 'other\n' > psrc/other.txt
(cd P && $M init >/dev/null && $M snapshot --agent setup ../psrc >/dev/null) || fail "seed"
# main proves t0/t1, so a later workspace based at 1 must be P4-rewritten
(cd P && $M workspace new p1 --base 1 >/dev/null) || fail "ws p1"
p4proof P/ws/p1/D.lean p1 0,1
(cd P && $M land --intent "p1 proofs" p1 >/dev/null) || fail "p1 land"

PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
(cd "$T/P" && exec "$D" serve --port $PORT) > d.log 2>&1 & PID=$!
for i in $(seq 300); do grep -q "ready on" d.log 2>/dev/null && break; sleep 0.1; done
grep -q "ready on" d.log || fail "daemon did not come up"

mkdir C; (cd C && $M workspace new q --base 1 --remote $URL >/dev/null) || fail "ws q"
(cd C && $M workspace new mover --base head --remote $URL >/dev/null) || fail "ws mover"
p4proof C/ws/q/D.lean q 0,1

# attempt 1: lands, and we pretend the client never saw the reply by putting the
# workspace's base marker and captured reads back exactly as retry_test.sh does
cp C/ws/q/.mochi/base base.saved
cp C/ws/q/.mochi/reads reads.saved 2>/dev/null || : > reads.saved
o1=$(cd C && $M land --intent "q proofs" q --json --remote $URL 2>&1); c1=$?
case "$o1" in *'"p4_dropped":[]'*) fail "P4 did not rewrite the landing (this test needs it to)";; esac
cp base.saved C/ws/q/.mochi/base; cp reads.saved C/ws/q/.mochi/reads

# THE UNCOVERED BIT: main moves again before the retry
echo 'moved' > C/ws/mover/other.txt
(cd C && $M land --agent mover --intent "someone else, after q landed" mover --remote $URL >/dev/null) \
  || fail "the mover's landing"

before=$( (cd P && $M log -n 100000 | wc -l) )
o2=$(cd C && $M land --intent "q proofs" q --json --remote $URL 2>&1); c2=$?
after=$( (cd P && $M log -n 100000 | wc -l) )

# the daemon must have seen BOTH attempts; without this the count below proves nothing
lands=$(grep -c 'request id=.*kind=agent:land ws=q ' d.log 2>/dev/null; true); lands=${lands:-0}
[ "$lands" -ge 2 ] || fail "the daemon logged $lands land requests for ws=q, not 2; the attempts did not both reach it"

echo "daemon saw $lands land requests for ws=q; changes $before -> $after"
echo "attempt 1 exit $c1, retry exit $c2"
if [ "$after" -gt "$before" ]; then
  echo "REPRODUCED: the retry landed again after main moved ($((after - before)) new change(s))"
  echo "  first reply: $(printf '%s' "$o1" | head -c 160)"
  echo "  retry reply: $(printf '%s' "$o2" | head -c 160)"
  exit 1
fi
echo "ok: the retry was recognised; nothing landed again"
exit 0
