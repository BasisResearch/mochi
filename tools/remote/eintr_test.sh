#!/bin/sh
# Interrupted system calls in the store layer (Mochi.Shell.Retry, c/mochi_fs.c). With
# tools/remote/eintr_shim.c preloaded:
# 1. injected EINTRs (and partial writes) on every .mochi system call, local commands:
#    every command succeeds and the store and outputs equal a run without the shim;
# 2. the same for `mochi pull` from a daemon (a clone kept current, as the fleet's publish
#    job does): the clone stays byte-identical to the server's store;
# 3. real signals (SIGALRM every 200 us, no SA_RESTART) while mochid serve and mochi wait
#    for a lock another process holds: they get it once it is released, and their
#    commands succeed.
# Usage: [BIN=DIR] tools/remote/eintr_test.sh [ROUNDS]   (after `lake build mochi mochid`; needs cc)
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); B=${BIN:-$R/spec/.lake/build/bin}; M=$B/mochi
N=${1:-30}
T=$(mktemp -d); cd "$T"
PID=; HOLD=; trap '[ -n "$PID" ] && kill $PID 2>/dev/null; [ -n "$HOLD" ] && kill $HOLD 2>/dev/null; wait 2>/dev/null; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
if [ "$(uname)" = Darwin ]; then
  cc -dynamiclib -O1 -o shim.so "$R/tools/remote/eintr_shim.c" || fail "cc"
  PRE=DYLD_INSERT_LIBRARIES
else
  cc -shared -fPIC -O1 -o shim.so "$R/tools/remote/eintr_shim.c" -ldl || fail "cc"
  PRE=LD_PRELOAD
fi
# run M with the shim: EINTR_RATE / EINTR_SIGNAL from the environment
shim() { env $PRE="$T/shim.so" EINTR_LOG="$T/elog" "$@"; }
tally() { awk '{for (i = 2; i <= NF; i++) { split($i, kv, "="); s[kv[1]] += kv[2] }} END {printf "%d EINTRs injected, %d partial writes, %d signals", s["injected"], s["partial"], s["signals"]}' elog; }

# 1. local commands, differential against a run without the shim
mkdir src; printf 'a\n' > src/f.txt
run() { # run DIR PREFIX...: the same commands in store DIR
  d=$1; shift
  (cd $d && "$@" $M init && "$@" $M snapshot --agent setup ../src) > $d.out 2>&1 || return 1
  i=0
  while [ $i -lt $N ]; do
    i=$((i + 1))
    printf 'line %d\n' $i >> src/f.txt
    (cd $d && "$@" $M snapshot --agent a --intent "s$i" ../src) >> $d.out 2>&1 || return 1
  done
  (cd $d && "$@" $M workspace new w --base head && printf 'w\n' >> ws/w/f.txt &&
    "$@" $M land --agent a --intent edit w && "$@" $M log && "$@" $M show f.txt) >> $d.out 2>&1 || return 1
}
cp src/f.txt f0; mkdir C E
run C || fail "control run: $(tail -3 C.out)"
cp f0 src/f.txt
EINTR_RATE=25 run E shim || fail "under injected EINTR: $(tail -3 E.out)"
unset EINTR_RATE   # (sh keeps an assignment before a function call)
grep -qi interrupted E.out && fail "interrupted: $(grep -i interrupted E.out)"
sed 's/[0-9]*ms//g' C.out > C.n; sed 's/[0-9]*ms//g' E.out > E.n
cmp -s C.n E.n || fail "outputs differ: $(diff C.n E.n | head -5)"
[ "$(cd C && $M log)" = "$(cd E && $M log)" ] || fail "logs differ"
cmp -s C/ws/w/f.txt E/ws/w/f.txt || fail "workspaces differ"
echo "local commands under injected EINTR: ok ($(tally))"
rm -f elog

# 2. pull from a daemon into a clone, under injected EINTR (the fleet publish job's case)
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
mkdir S; cp -R C/.mochi S/.mochi
(cd S && exec "$B/mochid" serve --port $PORT) > d.log 2>&1 & PID=$!
for i in $(seq 100); do grep -q ready d.log 2>/dev/null && break; sleep 0.1; done
$M clone $URL K >/dev/null || fail "clone"
mkdir L; (cd L && $M workspace new v --base head --remote $URL >/dev/null) || fail "workspace"
i=0
while [ $i -lt $N ]; do
  i=$((i + 1))
  printf 'remote %d\n' $i >> L/ws/v/f.txt
  (cd L && $M land --agent r --intent "r$i" v --remote $URL >/dev/null) || fail "remote land $i"
  (cd K && EINTR_RATE=25 EINTR_SEED=$i shim $M pull) > p.out 2>&1 || fail "pull $i under EINTR: $(cat p.out)"
done
kill $PID; wait $PID 2>/dev/null || true; PID=
for f in objects log; do cmp -s S/.mochi/$f K/.mochi/$f || fail "the clone's $f differs from the server's"; done
echo "pull under injected EINTR: ok ($(tally))"
rm -f elog

# 3. real signals while waiting for the lock
lockhold() { # lockhold DIR SECONDS: hold DIR/.mochi/lock in another process
  python3 -c 'import fcntl, sys, time
f = open(sys.argv[1] + "/.mochi/lock", "a"); fcntl.flock(f, fcntl.LOCK_EX)
print("held", flush=True); time.sleep(float(sys.argv[2]))' "$1" "$2" > hold.log & HOLD=$!
  for i in $(seq 100); do grep -q held hold.log 2>/dev/null && break; sleep 0.05; done
}
lockhold S 1.5
(cd S && EINTR_SIGNAL=200 shim "$B/mochid" serve --port $PORT) > d.log 2>&1 & PID=$!
for i in $(seq 100); do grep -q ready d.log 2>/dev/null && break; sleep 0.1; done
grep -q ready d.log || fail "mochid serve did not start after the lock was released: $(cat d.log)"
wait $HOLD; HOLD=
o=$(cd K && EINTR_SIGNAL=200 shim $M pull 2>&1) || fail "pull with signals: $o"
kill $PID; wait $PID 2>/dev/null || true; PID=
lockhold K 1
o=$(cd K && MOCHI_LOCK_WAIT=5 EINTR_SIGNAL=200 shim $M snapshot --agent s ../src 2>&1) || fail "snapshot waiting for the lock with signals: $o"
wait $HOLD; HOLD=
i=0
while [ $i -lt 10 ]; do
  i=$((i + 1)); printf 'sig %d\n' $i >> src/f.txt
  o=$(cd K && EINTR_SIGNAL=100 shim $M snapshot --agent s ../src 2>&1) || fail "snapshot with signals: $o"
done
(cd K && $M log >/dev/null) || fail "the store does not load"
grep -q "signals=[1-9]" elog || fail "no signal was delivered"
echo "real signals while waiting for the lock and landing: ok ($(tally))"
echo PASS
