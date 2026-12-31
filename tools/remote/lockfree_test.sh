#!/bin/sh
# Local commands on a store the mochid daemon holds (spec/Mochi/Crash/LockFree.lean).
# An agent lands N edits through `mochid serve` while local `mochi log`,
# `mochi forge changes` and `mochi conflicts` run in a loop on the daemon's store.
# Checked:
#  (a) no local read blocks (each finishes within 10 s) and each succeeds;
#  (b) every `mochi log` printed is a state the store really was in -- with the
#      newest-first listing (C27-R-log-parity) that means the OLDEST n changes, i.e.
#      the last n lines of the final listing -- and its count never goes down;
#  (c) a local command that writes (`snapshot`, local `workspace new`) fails fast
#      with the "locked by another process" message and changes nothing;
#  (d) after the daemon stops, local commands take the lock again as before.
# Usage: tools/remote/lockfree_test.sh [EDITS]   (after `lake build mochi mochid`)
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
N=${1:-40}
T=$(mktemp -d); cd "$T"
DPID=; RPID=
cleanup() { [ -n "$RPID" ] && kill $RPID 2>/dev/null; [ -n "$DPID" ] && kill -9 $DPID 2>/dev/null; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $1"; exit 1; }
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
# a portable timeout: run "$@", kill it after $1 seconds
tmo() { s=$1; shift; "$@" & p=$!; ( sleep "$s"; kill -9 $p 2>/dev/null ) & w=$!; wait $p; r=$?; kill $w 2>/dev/null; return $r; }

mkdir S C src
printf 'x = 0\n' > src/f.py
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$B/mochid" \
  --store "S" --source "src" --env "$T/genesis.env" >/dev/null || exit 1
. "$T/genesis.env"
(cd S && "$M" workspace new writer --base head && echo probe > ws/writer/probe) || exit 1
(cd S && exec "$B/mochid" serve --port $PORT) > daemon.log 2>&1 & DPID=$!
for w in $(seq 200); do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; sleep 0.05; done

# (c) writes fail fast with the message, and change nothing
cp S/.mochi/log log.before
(cd S && MOCHI_LOCK_WAIT=1 tmo 10 $M land writer) > w.out 2>&1 && fail "a local landing ran while the daemon holds the lock"
grep -q "locked by another process" w.out || fail "no clear message: $(cat w.out)"
(cd S && MOCHI_LOCK_WAIT=1 tmo 10 $M workspace new x --base head) > w.out 2>&1 && fail "a local workspace new ran"
grep -q "locked by another process" w.out || fail "no clear message: $(cat w.out)"
[ -d S/ws/x ] && fail "a refused workspace new wrote files"
cmp -s log.before S/.mochi/log || fail "a refused write changed the log"

# readers, until told to stop
touch reading
(
  i=0
  while [ -f reading ]; do
    i=$((i + 1))
    # -n: `mochi log` lists only the 20 most recent by default (C27-R-log-parity), and
    # this check is about the whole log, not its tail
    (cd S && tmo 10 $M log -n 1000000) > "rd.$i" 2> "rd.$i.err" || echo "log $i: $(cat rd.$i.err)" >> read.fail
    (cd S && tmo 10 $M forge changes) > /dev/null 2> f.err || echo "forge $i: $(cat f.err)" >> read.fail
    (cd S && tmo 10 $M conflicts) > /dev/null 2> c.err; [ $? -le 3 ] || echo "conflicts $i: $(cat c.err)" >> read.fail
  done
) & RPID=$!

(cd C && $M workspace new w --base head --remote $URL >/dev/null)
k=1
while [ $k -le $N ]; do
  printf 'x = %s\n' "$k" > C/ws/w/f.py
  (cd C && $M land --intent "edit $k" w --remote $URL >/dev/null) || fail "landing $k"
  k=$((k + 1))
done
rm reading; wait $RPID; RPID=

[ -f read.fail ] && fail "local reads failed: $(head -3 read.fail)"
(cd S && $M log -n 1000000) > final.log 2>/dev/null || true
# the daemon still holds the lock: this was a lock-free read too
nreads=$(ls rd.* | grep -vc err)
prev=0
for f in $(ls rd.* | grep -v err | sort -t. -k2 -n); do
  n=$(wc -l < "$f")
  tail -n "$n" final.log | cmp -s - "$f" || fail "$f is not a state the store was in (its $n changes are not the oldest $n of the final log)"
  [ "$n" -ge "$prev" ] || fail "$f has fewer changes than the read before it"
  prev=$n
done
[ "$(wc -l < final.log)" -eq $((N + 1)) ] || fail "final log has $(wc -l < final.log) changes, want $((N + 1))"

# (d) without the daemon, the lock is free again
kill $DPID; wait $DPID 2>/dev/null || true; DPID=
(cd S && tmo 30 $M refresh writer && tmo 30 $M land --agent after writer >/dev/null) || fail "a local write after the daemon stopped"
echo "OK: $nreads lock-free log reads during $N landings, each a state the store was in; writes refused fast"
