#!/bin/sh
# End-to-end check that a REFUSED `mochi refresh` leaves the store alone
# (C27-R-refresh-refusal-writes, found by tools/fuzz): with several heads on `main`, refresh
# lands a merge change before the gate that can refuse it, so a refusal used to move `main`
# while telling the agent its workspace was unchanged.
#
# Two cases, each its own store, both taken from the fuzzer's reproductions:
#   exit 1  the workspace read a file main has changed ("land first, then refresh")
#   exit 4  main has an open conflict that is not from these edits ("your workspace is
#           unchanged")
# Each asserts .mochi/objects and .mochi/log are byte-identical across the refusal.
# Usage: tools/refresh_refusal_test.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] && [ -x "$D" ] || { echo "refused refresh writes nothing: skipped (no binaries)"; exit 0; }
SPID1=; SPID2=
T=$(mktemp -d); trap 'kill $SPID1 $SPID2 2>/dev/null; rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
wait_up() { i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$1/api" 2>/dev/null && return 0; i=$((i+1)); sleep 0.05; done; return 1; }

# ---- case 1: exit 1, a read file moved under the workspace
mkdir -p "$T/one"; cd "$T/one" || exit 1
# C27-R-daemon-crash-flake: a derived port (PORT + N) is not free just because PORT
# was; a helper server bound to one failed with EADDRINUSE about once in nine runs.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
mkdir -p S/src A Bu
printf 'g1\ng2\n' > S/src/g.txt
printf 'h\n' > S/src/d_h.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID1=$!
wait_up "$URL" || fail "daemon"
$M workspace new a --base 1 --remote $URL >/dev/null 2>&1 || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"
(cd Bu && $M land --agent b --intent "b lands" b --remote $URL >/dev/null) || fail "land b"
printf 'g.txt\n' > Bu/ws/b/.mochi/reads
printf 'g1\ng2\nfrom-a\n' > ws/a/g.txt
$M land --agent a --intent "a lands" a --remote $URL >/dev/null || fail "land a"
before=$(wc -c < S/.mochi/objects); beforelog=$(wc -c < S/.mochi/log)
out=$(cd Bu && $M refresh b --remote $URL 2>&1); rc=$?
after=$(wc -c < S/.mochi/objects); afterlog=$(wc -c < S/.mochi/log)
echo "$out" | sed 's/^/  1| /'
case "$out" in *refused*) ;; *) fail "case 1 no longer refuses; the fixture needs fixing" ;; esac
[ "$rc" = 1 ] || fail "case 1: expected exit 1, got $rc"
[ "$before" = "$after" ] || fail "case 1: a refused refresh appended to .mochi/objects ($before -> $after B)"
[ "$beforelog" = "$afterlog" ] || fail "case 1: a refused refresh appended to .mochi/log ($beforelog -> $afterlog B)"
case "$out" in *"landed"*) fail "case 1: the refusal says a change landed" ;; esac
kill $SPID1 2>/dev/null; wait $SPID1 2>/dev/null

# ---- case 2: exit 4, main carries an open conflict the workspace did not make
mkdir -p "$T/two"; cd "$T/two" || exit 1
PORT2=$(python3 "$B/../../../../tools/remote/free_port.py"); URL2=http://127.0.0.1:$PORT2
mkdir -p S/src A Bu Cu
printf 'f1\nf2\n' > S/src/f.txt
printf 'g1\n' > S/src/g.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed 2"
echo tok > token
(cd S && exec "$D" serve --port $PORT2 --token-file ../token) > serve.log 2>&1 & SPID2=$!
wait_up "$URL2" || fail "daemon 2"
(cd A  && $M workspace new a --base 1 --remote $URL2 >/dev/null 2>&1) || fail "ws a2"
(cd Bu && $M workspace new b --base 1 --remote $URL2 >/dev/null 2>&1) || fail "ws b2"
printf 'f1\nfrom-a\n' > A/ws/a/f.txt
printf 'f1\nfrom-b\n' > Bu/ws/b/f.txt
printf 'f.txt\n' > Bu/ws/b/.mochi/reads
(cd A  && $M land --agent a --intent "a changes f" a --remote $URL2 >/dev/null) || fail "land a2"
(cd Bu && $M land --agent b --intent "b changes f" b --remote $URL2 >/dev/null 2>&1)
(cd A && $M conflicts --remote $URL2) | grep -q "conflicted file" || fail "no open file conflict on main"
(cd Cu && $M workspace new c --base 1 --remote $URL2 >/dev/null 2>&1) || fail "ws c"
printf 'g1\nfrom-c\n' > Cu/ws/c/g.txt
before=$(wc -c < S/.mochi/objects); beforelog=$(wc -c < S/.mochi/log)
out=$(cd Cu && $M refresh c --remote $URL2 2>&1); rc=$?
after=$(wc -c < S/.mochi/objects); afterlog=$(wc -c < S/.mochi/log)
echo "$out" | sed 's/^/  2| /'
case "$out" in *refused*) ;; *) fail "case 2 no longer refuses; the fixture needs fixing" ;; esac
[ "$rc" = 4 ] || fail "case 2: expected exit 4, got $rc"
[ "$before" = "$after" ] || fail "case 2: a refused refresh appended to .mochi/objects ($before -> $after B)"
[ "$beforelog" = "$afterlog" ] || fail "case 2: a refused refresh appended to .mochi/log ($beforelog -> $afterlog B)"
case "$out" in *"landed"*) fail "case 2: the refusal says a change landed" ;; esac

echo "refused refresh writes nothing: ok"
