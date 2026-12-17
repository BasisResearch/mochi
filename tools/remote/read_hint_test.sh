#!/bin/sh
# Valid remote-only reads explain how to run them, without dumping all usage.
set -eu
R=$(cd "$(dirname "$0")/../.." && pwd)
M=${MOCHI:-$R/spec/.lake/build/bin/mochi}
T=$(mktemp -d)
PID=
trap 'if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || :; wait "$PID" 2>/dev/null || :; fi; rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE
cd "$T"
fail() { echo "FAIL: $*"; exit 1; }
check() {
  set +e
  "$M" "$@" >out 2>err
  code=$?
  set -e
  [ "$code" = 2 ] || fail "$*: exit $code"
  [ ! -s out ] || fail "$*: unexpected stdout"
  grep -q 'needs --remote URL' err || fail "$*: no remote hint: $(cat err)"
  ! grep -q '^usage:' err || fail "$*: dumped usage"
  [ "$(wc -c <err)" -lt 240 ] || fail "$*: excessive error"
}
# The hint also works before a store exists, and with remote read flags.
check blame a.txt
check history a.txt --json
set +e
"$M" log -n 3 >out 2>err
code=$?
set -e
[ "$code" = 1 ] && grep -q 'no .mochi here' err || fail 'local log without store'
check show 1 --fresh
"$M" init >/dev/null
mkdir source
printf 'base\n' >source/a.txt
"$M" snapshot source >/dev/null
check blame a.txt --json
check history a.txt
"$M" log -n 0 --fresh --json >out 2>err || fail 'local JSON log'
grep -q '"changes"' out && [ ! -s err ] || fail 'local JSON log payload'
check show 1
# Existing local forms and actual parse errors retain their meanings.
"$M" log >out
grep -q '1' out || fail 'local log stopped working'
"$M" show a.txt >out
[ "$(cat out)" = base ] || fail 'local show PATH stopped working'
"$M" show --at 1 a.txt >out
[ "$(cat out)" = base ] || fail 'local show --at stopped working'
set +e
"$M" log -n nope >out 2>err
code=$?
set -e
[ "$code" = 2 ] && grep -q '^usage:' err || fail 'invalid count is not a parse error'
# Supplying the requested option still reaches the read endpoints.
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$R/tools/remote/free_port.py")
URL=http://127.0.0.1:$PORT
"$R/spec/.lake/build/bin/mochid" serve --hot --no-mapped --port "$PORT" >daemon.log 2>&1 & PID=$!
for i in $(seq 100); do grep -q ready daemon.log && break; sleep .1; done
grep -q ready daemon.log || fail 'daemon did not start'
for words in 'blame a.txt' 'history a.txt' 'log -n 1' 'show 1'; do
  # Static fixture arguments, deliberately split into command words.
  "$M" $words --remote "$URL" >out 2>err || fail "remote $words: $(cat err)"
  [ -s out ] && [ ! -s err ] || fail "remote $words did not answer cleanly"
done
# Head 1190 also routes checkpoint clones through their recorded remote.
"$M" clone --checkpoint "$URL" checkpoint >out 2>err || fail "checkpoint clone: $(cat err)"
for words in 'blame a.txt' 'history a.txt' 'log -n 1' 'show 1'; do
  (cd checkpoint && "$M" $words) >out 2>err || fail "checkpoint $words: $(cat err)"
  [ -s out ] && [ ! -s err ] || fail "checkpoint $words did not use its remote"
done
echo 'read hints: 20 cases, PASS'
