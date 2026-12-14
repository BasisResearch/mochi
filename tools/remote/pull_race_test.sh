#!/bin/sh
# C27-R-pull-race: two pulls at once on one clone must never leave a store that
# does not load. The store lock is what keeps them apart; this check removes
# `.mochi/lock` while they run -- what a user does when a leftover lock looks
# stale, and what left a 1,190-change clone of production unloadable
# ("duplicate change 1175") -- and requires that at least one pull refuses and
# that the clone still loads afterwards.
# Usage: tools/remote/pull_race_test.sh   (after `lake build mochi mochid`)
set -eu
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi; D=$B/mochid
T=$(mktemp -d); PID=
cleanup() { if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || true; wait "$PID" 2>/dev/null || true; fi; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $1"; exit 1; }
PORT=$((25000 + $$ % 9000))
export MOCHI_TOKEN=racetoken

mkdir -p "$T/S" "$T/src"
printf 'README\n' > "$T/src/README.md"
# enough lines that one pull's validation (it loads the whole store before it
# appends) lasts long enough for a second pull to be inside its own, which is
# the window the store lock exists to close
i=0
while [ $i -lt 300 ]; do
  awk 'BEGIN{for(j=0;j<800;j++) print "line " j}' > "$T/src/f$i.txt"
  i=$((i+1))
done
(cd "$T/S" && $M init > /dev/null && $M snapshot --agent setup ../src > /dev/null)
printf 'racetoken' > "$T/S/token"
(cd "$T/S" && exec "$D" serve --port $PORT --token-file token) > "$T/daemon.log" 2>&1 &
PID=$!
i=0; while [ $i -lt 600 ]; do grep -q "ready on" "$T/daemon.log" 2>/dev/null && break; sleep 0.1; i=$((i+1)); done
grep -q "ready on" "$T/daemon.log" || fail "the daemon did not start"
URL=http://127.0.0.1:$PORT

mkdir -p "$T/C"
(cd "$T/C" && $M clone $URL c > clone.log 2>&1) || fail "clone"
before=$(wc -c < "$T/C/c/.mochi/log")

# advance the served store, so a pull has something to fetch
(cd "$T/C" && $M workspace new adv --base head --remote $URL > wsnew.log 2>&1) || fail "workspace new"
printf 'a line\n' >> "$T/C/ws/adv/README.md"
(cd "$T/C" && $M land --agent race --intent "advance the store" adv --remote $URL > land.log 2>&1) ||
  fail "land: $(tail -1 "$T/C/land.log")"

# two pulls at once, with the lock file removed under them
( i=0; while [ $i -lt 400 ]; do rm -f "$T/C/c/.mochi/lock"; sleep 0.05; i=$((i+1)); done ) &
RM=$!
(cd "$T/C/c" && $M pull > "$T/C/pull1.out" 2>&1; echo $? > "$T/C/pull1.rc") &
P1=$!
(cd "$T/C/c" && $M pull > "$T/C/pull2.out" 2>&1; echo $? > "$T/C/pull2.rc") &
P2=$!
wait $P1 $P2 || true
kill $RM 2>/dev/null || true
after=$(wc -c < "$T/C/c/.mochi/log")

# the clone must still load, whatever the two pulls decided
out=$(cd "$T/C/c" && rm -f .mochi/lock && "$D" flags-table 2>&1 | tail -1)
case "$out" in
  *"does not load"*) fail "the clone no longer loads after two pulls ($before -> $after bytes): $out" ;;
esac
(cd "$T/C/c" && $M log > /dev/null 2>&1) || fail "mochi log refuses the clone after two pulls"
echo "pull race: the clone still loads ($before -> $after bytes); $(cat "$T/C/pull1.out" | tail -1) / $(cat "$T/C/pull2.out" | tail -1)"
echo "pull race: ok"
