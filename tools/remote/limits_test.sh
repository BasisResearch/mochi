#!/bin/sh
# The daemon's limits (C18 daemon, Remote/Limits.lean): the token, size caps,
# slow heads, bounded reads with landings still admitted, the read soft cap,
# and the landing time and memory caps (C27-D-overcap: the plan is computed in
# a child, stopped alone at a cap; the landing is refused, nothing is written,
# the daemon keeps serving. In-process caps also refuse only the request
# (C27-R-parent-cap-refusal); its late result must have no effects).
# Usage: tools/remote/limits_test.sh   (after `lake build mochi mochid`)
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
T=$(mktemp -d); cd "$T"
DPID=
trap '[ -n "$DPID" ] && kill -9 $DPID 2>/dev/null; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; echo "--- daemon log:"; tail -10 "$T/daemon.log"; exit 1; }
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
export MOCHI_TOKEN=test-token
echo test-token > token

mkdir S C src
for i in $(seq 40); do printf 'def f%s():\n    return %s\n' $i $i > src/m$i.py; done
(cd S && $M init >/dev/null && $M snapshot --agent setup ../src >/dev/null)
start() {
  (cd S && exec "$B/mochid" serve --port $PORT --token-file ../token "$@") >> daemon.log 2>&1 & DPID=$!
  for w in $(seq 200); do curl -s -o /dev/null "$URL/api" 2>/dev/null && return 0; sleep 0.05; done
  fail "the daemon did not start"
}
code() { curl -s -o /dev/null -w '%{http_code}' "$@"; }
alive() {
  state=$(ps -o stat= -p "$DPID" 2>/dev/null) || return 1
  case "$state" in ''|*Z*) return 1 ;; esac
}

start --reads 1 --head-ms 1000
# the token
[ "$(code -X POST --data-binary x "$URL/api/v1")" = 401 ] || fail "landing route without a token"
[ "$(code -X POST -H 'Authorization: Bearer nope' --data-binary x "$URL/api/v1")" = 401 ] || fail "wrong token"
[ "$(code -X POST -H 'Authorization: Bearer test-token' --data-binary x "$URL/api/v1")" = 200 ] || fail "right token"
(cd C && $M workspace new w --base head --remote $URL >/dev/null) || fail "workspace with the token"
# size caps, refused from the head (no body is sent)
[ "$(code -X POST -H 'Content-Length: 70000' -H 'Expect:' --data-binary x "$URL/api/v1/read")" = 413 ] || fail "read cap"
s=$(printf 'POST /api/v1 HTTP/1.1\r\nHost: x\r\nAuthorization: Bearer test-token\r\nContent-Length: 999999999999\r\n\r\n' |
  nc -w 3 127.0.0.1 $PORT | head -1)
case "$s" in *413*) ;; *) fail "landing cap: $s" ;; esac
# chunked bodies
[ "$(code -X POST -H 'Transfer-Encoding: chunked' --data-binary x "$URL/api/v1/read")" = 411 ] || fail "chunked"
# a slow head is cut off at the head deadline
s=$( (printf 'GET /api HTTP/1.1\r\n'; sleep 2) | nc -w 4 127.0.0.1 $PORT | head -1)
case "$s" in *400*) ;; *) fail "slow head: $s" ;; esac
# C27-R-refusal-journal: each of those refusals is in the journal, with its
# status and reason, in the same `request id=` shape an answered request gets.
# They used to be answered and forgotten, which is why a day of agents hitting
# 400s left production's journal with nothing in it but two memory caps.
for want in "status=401 reason=no-token" "status=413 reason=too-large" \
            "status=411 reason=chunked-body" "status=400 reason=slow-head"; do
  grep -q "request id=.*$want outcome=refused" daemon.log ||
    fail "no journal line for '$want' ($(grep -c 'outcome=refused' daemon.log) refusal lines in all)"
done
# and the time is the request's own, not zero: the slow head took the head deadline
grep -qE "request id=.*ms=[1-9][0-9]{2,}.*status=400 reason=slow-head" daemon.log ||
  fail "the slow head's journal line does not carry how long it took: $(grep 'reason=slow-head' daemon.log)"
echo "token, size caps, chunked and slow heads: refused, each with a journal line"

# reads beyond the bound get 503, while a landing is still admitted and lands
pids=
for i in $(seq 60); do (code "$URL/api/forge/bundle" > r$i) & pids="$pids $!"; done
echo '# while reads run' >> C/ws/w/m1.py
(cd C && $M land w --remote $URL > land.out) || fail "landing during reads: $(cat C/land.out)"
wait $pids
codes=$(for f in r*; do cat $f; echo; done)
ok=$(printf '%s\n' "$codes" | grep -c '^200$' || true); busy=$(printf '%s\n' "$codes" | grep -c '^503$' || true)
[ $((ok + busy)) -eq 60 ] || fail "reads answered other than 200/503: $(printf '%s\n' "$codes" | sort | uniq -c)"
[ "$busy" -gt 0 ] || fail "no read was refused with one read slot"
grep -q landed C/land.out || fail "the landing did not land"
echo "60 parallel reads with 1 slot: $ok answered, $busy refused (503); the landing landed meanwhile"
kill -9 $DPID; DPID=

# the landing time cap. A plan that ends past the cap is refused ('not
# landed', nothing written); a plan still running at the cap is refused too,
# and its result is discarded when it eventually finishes.
start --land-hard-ms 1
cp S/.mochi/log log.before
cp S/.mochi/objects objects.before
echo '# capped' >> C/ws/w/m2.py
# big enough that planning it takes longer than 1 ms however fast the landing
# path gets (a one-file landing often plans in under 1 ms and lands, which is
# how this step used to flake); a plan still running at the watchdog's look
# gives the same reply and writes nothing. The margin is measured rather than
# hoped for (C27-R-limits-flake): on the Framework at change 736 this landing is
# still refused at a 32 ms cap and only lands at 64 ms, so 1 ms clears it by
# more than 32x, where the one-file landing it replaced lands from 8 ms up.
for i in $(seq 300); do printf 'def h():\n    return %s\n' $i > C/ws/w/cap$i.py; done
set +e; out=$(cd C && $M land w --remote $URL 2>&1); set -e
case "$out" in *"exceeded the server's time cap"*) ;; *) fail "landing cap reply: $out" ;; esac
# and the server's own record that it refused this one at the cap, so the step
# cannot pass for some other reason: a plan that comes in under the cap lands
# instead and writes no such line.
grep -q "exceeded the time cap while being planned" daemon.log || fail "no log of the refusal at the 1 ms cap"
cmp -s log.before S/.mochi/log || fail "a capped landing wrote to the log"
kill -9 $DPID 2>/dev/null || true
# big enough to still be planning past the cap however fast the landing path gets
for i in $(seq 6000); do printf 'def g():\n    return %s\n' $i > C/ws/w/big$i.py; done
# C27-D-overcap: the plan is computed in a child, which is stopped at the cap
# alone: the landing is refused, nothing is written, the daemon keeps serving.
# From an empty log, so the refusal grepped for below is this step's own and not
# the 1 ms step's, which writes the same line.
: > daemon.log
start --land-hard-ms 150
set +e; out=$(cd C && $M land w --remote $URL 2>&1); set -e
case "$out" in *"exceeded the server's time cap"*) ;; *) fail "big landing cap reply: $out" ;; esac
# the reply says the server kept running, and does not promise a restart
case "$out" in *"the server kept running"*) ;; *) fail "the child cap reply does not say the server kept running: $out" ;; esac
case "$out" in *"restarts after this"*) fail "the child cap reply promises a restart: $out" ;; esac
sleep 1
alive || fail "the daemon stopped for a plan past the time cap (planned in a child)"
grep -q "exceeded the time cap while being planned (in a child); refused" daemon.log || fail "no log of the refusal"
cmp -s log.before S/.mochi/log || fail "a capped landing wrote to the log"
(cd C && $M workspace new w2 --base head --remote $URL >/dev/null) || fail "the daemon did not serve after a capped plan"
echo "landing time cap (child): refused, nothing written, the daemon still serving"
kill -9 $DPID; DPID=
# the memory cap, the same way (Linux: the child's address space is limited)
if [ "$(uname)" = Linux ]; then
  start --land-mem-mb 16
  set +e; out=$(cd C && $M land w --remote $URL 2>&1); set -e
  case "$out" in *"exceeded the server's memory cap"*) ;; *) fail "landing memory cap reply: $out" ;; esac
  sleep 1
  alive || fail "the daemon stopped for a plan past the memory cap (planned in a child)"
  grep -q "exceeded the memory cap while being planned (in a child); refused" daemon.log || fail "no log of the memory refusal"
  cmp -s log.before S/.mochi/log || fail "a landing past the memory cap wrote to the log"
  (cd C && $M workspace new w3 --base head --remote $URL >/dev/null) || fail "the daemon did not serve after a plan past the memory cap"
  echo "landing memory cap (child): refused, nothing written, the daemon still serving"
  kill -9 $DPID; DPID=
else
  echo "landing memory cap (child): skipped (RLIMIT_AS is Linux's)"
fi
# C27-R-parent-cap-refusal: retain the default-lane assertions, then repeat
# with strict FIFO so the next request is also a completion barrier.
for ordering in default fifo; do
  set --
  if [ "$ordering" = fifo ]; then set -- --no-write-lane; fi
  : > daemon.log
  start --land-hard-ms 150 --plan-in-process "$@"
  set +e; out=$(cd C && $M land w --remote $URL 2>&1); set -e
  case "$out" in *"exceeded the server's time cap"*) ;; *) fail "big landing cap reply (in-process): $out" ;; esac
  sleep 1
  alive || fail "the daemon stopped for an in-process planning cap"
  grep -q "exceeded the time cap while being planned; refused" daemon.log || fail "no request-local parent refusal"
  if grep -q "while being planned; exiting" daemon.log; then fail "parent cap still exits the daemon"; fi
  cmp -s log.before S/.mochi/log || fail "a capped parent wrote to the log"
  cmp -s objects.before S/.mochi/objects || fail "a capped parent wrote objects"
  [ "$(code "$URL/api/project")" = 200 ] || fail "the daemon did not answer after a parent cap"
  (cd C && $M workspace new "after-parent-cap-$ordering" --base head --remote $URL >/dev/null) || fail "the next request did not finish after a parent cap"
  # Default checks progress and a finite no-write window. With --no-write-lane,
  # this accepted request cannot overtake the refused job: its original
  # computation has finished, been retired and crossed the completion gate.
  cmp -s log.before S/.mochi/log || fail "a late capped parent wrote to the log"
  cmp -s objects.before S/.mochi/objects || fail "a late capped parent wrote objects"
  echo "parent cap ($ordering): refused, survived, no late effects, daemon and next request survive"
  kill -9 $DPID; DPID=
done
# Remove the test's deliberately tiny budget, then verify the refused work
# can still be landed. This restart is explicit, not a watchdog side effect.
start
(cd C && $M land w --remote $URL >/dev/null) || fail "uncapped retry after the parent refusal"
echo "landing time cap (in-process): the uncapped retry lands the original edits"

echo PASS
