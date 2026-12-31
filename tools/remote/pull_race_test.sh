#!/bin/sh
# Raw updates of existing stores are forbidden. Concurrent local edits must serialize.
. "$(dirname "$0")/../fuzz/checked_store.sh"
set -eu
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi; D=$B/mochid
T=$(mktemp -d); PID=
cleanup() { if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || true; wait "$PID" 2>/dev/null || true; fi; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $1"; exit 1; }
PORT=$((25000 + $$ % 9000))
export MOCHI_TOKEN=racetoken

mkdir -p "$T/L" "$T/lsrc"
printf 'one\n' > "$T/lsrc/a.txt"
checked_store "$M" "$T/L" "$T/lsrc"
before=$(cksum "$T/L/.mochi/objects" "$T/L/.mochi/log")
code=0
(cd "$T/L" && "$M" pull) >"$T/out" 2>&1 || code=$?
[ "$code" = 2 ] && [ "$before" = "$(cksum "$T/L/.mochi/objects" "$T/L/.mochi/log")" ] || fail "pull still supported"
(cd "$T/L" && $M workspace new w1 --base head > /dev/null 2>&1)
(cd "$T/L" && $M workspace new w2 --base head > /dev/null 2>&1)
printf 'from w1\n' >> "$T/L/ws/w1/a.txt"
printf 'from w2\n' >> "$T/L/ws/w2/a.txt"
lbefore=$(wc -c < "$T/L/.mochi/log")
( i=0; while [ $i -lt 200 ]; do rm -f "$T/L/.mochi/lock"; sleep 0.05; i=$((i+1)); done ) &
RM2=$!
(cd "$T/L" && $M land --agent w1 --intent "w1 lands" w1 > "$T/land1.out" 2>&1) &
LP1=$!
(cd "$T/L" && $M land --agent w2 --intent "w2 lands" w2 > "$T/land2.out" 2>&1) &
LP2=$!
wait $LP1 $LP2 || true
kill $RM2 2>/dev/null || true
lafter=$(wc -c < "$T/L/.mochi/log")
lout=$(cd "$T/L" && rm -f .mochi/lock && "$D" flags-table 2>&1 | tail -1)
case "$lout" in
  *"does not load"*) fail "the store no longer loads after two lands ($lbefore -> $lafter bytes): $lout" ;;
esac
(cd "$T/L" && $M log > /dev/null 2>&1) || fail "mochi log refuses the store after two lands"
echo "land race: the store still loads ($lbefore -> $lafter bytes); $(tail -1 "$T/land1.out") / $(tail -1 "$T/land2.out")"
echo "pull race: ok"
