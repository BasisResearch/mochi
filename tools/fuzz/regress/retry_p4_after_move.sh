#!/bin/sh
# A competing proof stays private, even after the checked head advances again.
. "$(dirname "$0")/../checked_store.sh"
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
checked_store "$M" "P" "psrc" || fail "seed"
# The checked root contains p1 proofs.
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

(cd C && stale_proposal "$M" ../P q D.lean --json --remote "$URL") || fail "first attempt"
echo moved >C/ws/mover/other.txt
(cd C && "$M" land mover --remote "$URL") || fail "mover"
(cd C && stale_proposal "$M" ../P q D.lean --json --remote "$URL") || fail "second attempt"
(cd P && "$M" show D.lean) | cmp - P/ws/p1/D.lean || fail "main's proof changed"
grep -q 'theorem t2' C/ws/q/D.lean || fail "new proof lost"
[ "$(grep -c 'request id=.*kind=agent:land ws=q ' d.log)" = 2 ] || fail "expected exactly two requests"
echo "no second submission or duplicate after main moved"
