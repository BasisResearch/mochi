#!/bin/sh
# Interrupted system calls in the store layer (Mochi.Shell.Retry, c/mochi_fs.c). With
# tools/remote/eintr_shim.c preloaded:
# 0. `workspace new` (at head, by number, --from) and `land`, once for every file call they
#    make, on the store and the workspace alike, with that one call interrupted: the reply,
#    the workspaces and main are those of an uninterrupted run;
# 1. injected EINTRs (and partial writes) on every .mochi system call, local commands:
#    every command succeeds and the store and outputs equal a run without the shim;
# 2. the same for `mochi clone` from a daemon between landings: each clone is byte-identical
#    to the server's store;
# 3. real signals (SIGALRM every 200 us, no SA_RESTART) while mochid serve and mochi wait
#    for a lock another process holds: they get it once it is released, and their
#    commands succeed;
# 4. a daemon under injected EINTR checks out and lands for a client.
# Usage: [BIN=DIR] tools/remote/eintr_test.sh [ROUNDS]   (after `lake build mochi mochid`; needs cc)
. "$(dirname "$0")/../fuzz/checked_store.sh"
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
# the last command of a background subshell: that subshell becomes the daemon, so $! is it
served() { exec env $PRE="$T/shim.so" EINTR_LOG="$T/elog" "$B/mochid" serve "$@"; }
tally() { awk '{for (i = 2; i <= NF; i++) { split($i, kv, "="); s[kv[1]] += kv[2] }} END {printf "%d EINTRs injected, %d partial writes, %d signals", s["injected"], s["partial"], s["signals"]}' elog; }

mkdir src G; printf 'a\n' > src/f.txt
checked_store "$M" G src

# 0. one interruption at every point
unset MOCHI_REMOTE
cp -R G Q; (cd Q && $M workspace new e --base head >/dev/null && printf 'b\n' >> ws/e/f.txt && printf 'n\n' > ws/e/new.txt)
export T M PRE
cat > point.sh <<'P'
# point.sh K ARGS...: ARGS in a fresh copy of the store with call K interrupted (0: none)
k=$1; shift; o=$T/pt/$k; cp -R "$T/Q" "$o.d"; cd "$o.d"; rc=0
env $PRE="$T/shim.so" EINTR_ALL=1 EINTR_AT=$k EINTR_LOG="$o.log" "$M" "$@" > "$o.reply" 2>&1 || rc=$?
{ echo "exit $rc"; sed 's/[0-9]*ms//g' "$o.reply"
  find ws \( -type f -o -type l \) ! -name created ! -name start | LC_ALL=C sort | while read -r f; do
    ls -l "$f" | cut -c1-10; echo "$f"; cksum < "$f"; done
  "$M" log | wc -l; "$M" show f.txt; "$M" show new.txt; } > "$o.out" 2>&1
rm -rf "$o.d"
P
every() { # every ARGS...
  rm -rf pt; mkdir pt; sh point.sh 0 "$@"; grep -q '^exit 0$' pt/0.out || fail "uninterrupted: $(cat pt/0.reply)"
  lo=1; while :; do
    seq $lo $((lo + 31)) | xargs -P 8 -I{} sh point.sh {} "$@"
    grep -q 'call=' pt/$((lo + 31)).log || break
    lo=$((lo + 32))
  done
  points=0
  for l in $(grep -l 'call=' pt/*.log); do
    points=$((points + 1))
    cmp -s pt/0.out "${l%.log}.out" ||
      fail "$* with$(sed 's/.*signals=0//' "$l") interrupted: $(diff pt/0.out "${l%.log}.out" | head -5)"
  done
  [ $points -gt 20 ] || fail "$*: only $points calls seen; the shim is not in the way"
  echo "$*: the same result with any one of its $points file calls interrupted"
}
every workspace new v --base head
every workspace new v --base 1
every workspace new v --base head --from e
every land e
rm -rf pt Q

# 1. local commands, differential against a run without the shim
run() { # run DIR PREFIX...: the same commands in store DIR
  d=$1; shift
  mkdir $d; cp -R G/.mochi $d/.mochi
  (cd $d && "$@" $M workspace new w --base head) > $d.out 2>&1 || return 1
  i=0
  while [ $i -lt $N ]; do
    i=$((i + 1))
    printf 'line %d\n' $i >> $d/ws/w/f.txt
    (cd $d && "$@" $M land --agent a --intent "s$i" w) >> $d.out 2>&1 || return 1
  done
  (cd $d && "$@" $M log && "$@" $M show f.txt) >> $d.out 2>&1 || return 1
}
run C || fail "control run: $(tail -3 C.out)"
EINTR_RATE=25 run E shim || fail "under injected EINTR: $(tail -3 E.out)"
unset EINTR_RATE   # (sh keeps an assignment before a function call)
grep -qi interrupted E.out && fail "interrupted: $(grep -i interrupted E.out)"
sed 's/[0-9]*ms//g' C.out > C.n; sed 's/[0-9]*ms//g' E.out > E.n
cmp -s C.n E.n || fail "outputs differ: $(diff C.n E.n | head -5)"
[ "$(cd C && $M log)" = "$(cd E && $M log)" ] || fail "logs differ"
cmp -s C/ws/w/f.txt E/ws/w/f.txt || fail "workspaces differ"
echo "local commands under injected EINTR: ok ($(tally))"
rm -f elog

# 2. clone from a daemon under injected EINTR
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
mkdir S; cp -R C/.mochi S/.mochi
(cd S && exec "$B/mochid" serve --port $PORT) > d.log 2>&1 & PID=$!
for i in $(seq 100); do grep -q ready d.log 2>/dev/null && break; sleep 0.1; done
mkdir L; (cd L && $M workspace new v --base head --remote $URL >/dev/null) || fail "workspace"
i=0
while [ $i -lt $N ]; do
  i=$((i + 1))
  printf 'remote %d\n' $i >> L/ws/v/f.txt
  (cd L && $M land --agent r --intent "r$i" v --remote $URL >/dev/null) || fail "remote land $i"
  rm -rf K
  (export EINTR_RATE=25 EINTR_SEED=$i; shim $M clone $URL K) > p.out 2>&1 || fail "clone $i under EINTR: $(cat p.out)"
  for f in objects log; do cmp -s S/.mochi/$f K/.mochi/$f || fail "clone $i: $f differs from the server's"; done
done
kill $PID; wait $PID 2>/dev/null || true; PID=
echo "clone under injected EINTR: ok ($(tally))"
rm -f elog

# 3. real signals while waiting for the lock
lockhold() { # lockhold DIR SECONDS: hold DIR/.mochi/lock in another process
  python3 -c 'import fcntl, sys, time
f = open(sys.argv[1] + "/.mochi/lock", "a"); fcntl.flock(f, fcntl.LOCK_EX)
print("held", flush=True); time.sleep(float(sys.argv[2]))' "$1" "$2" > hold.log & HOLD=$!
  for i in $(seq 100); do grep -q held hold.log 2>/dev/null && break; sleep 0.05; done
}
lockhold S 1.5
(cd S; export EINTR_SIGNAL=200; served --port $PORT) > d.log 2>&1 & PID=$!
for i in $(seq 100); do grep -q ready d.log 2>/dev/null && break; sleep 0.1; done
grep -q ready d.log || fail "mochid serve did not start after the lock was released: $(cat d.log)"
wait $HOLD; HOLD=
rm -rf K; o=$(EINTR_SIGNAL=200 shim $M clone $URL K 2>&1) || fail "clone with signals: $o"
kill $PID; wait $PID 2>/dev/null || true; PID=
(cd K && $M workspace new s --base head >/dev/null) || fail "a workspace of the clone"
printf 'waited\n' >> K/ws/s/f.txt
lockhold K 1
o=$(cd K && MOCHI_LOCK_WAIT=5 EINTR_SIGNAL=200 shim $M land --agent s s 2>&1) || fail "land waiting for the lock with signals: $o"
wait $HOLD; HOLD=
i=0
while [ $i -lt 10 ]; do
  i=$((i + 1)); printf 'sig %d\n' $i >> K/ws/s/f.txt
  o=$(cd K && EINTR_SIGNAL=100 shim $M land --agent s s 2>&1) || fail "land with signals: $o"
done
(cd K && $M show f.txt) | cmp - K/ws/s/f.txt || fail "the store does not hold what landed"
grep -q "signals=[1-9]" elog || fail "no signal was delivered"
echo "real signals while waiting for the lock and landing: ok ($(tally))"
rm -f elog

# 4. the daemon's own calls
mkdir D; cp -R G/.mochi D/.mochi
(cd D; export EINTR_RATE=10 EINTR_SEED=7; served --port $PORT) > d.log 2>&1 & PID=$!
for i in $(seq 300); do grep -q 'ready on' d.log 2>/dev/null && break; sleep 0.1; done
grep -q 'ready on' d.log || fail "mochid did not start under EINTR: $(tail -3 d.log)"
mkdir A; (cd A && $M workspace new v --base head --remote $URL >/dev/null) || fail "served checkout under EINTR"
i=0
while [ $i -lt 10 ]; do
  i=$((i + 1)); printf 'served %d\n' $i >> A/ws/v/f.txt
  o=$(cd A && $M land --agent r --intent "d$i" v --remote $URL 2>&1) || fail "served land $i under EINTR: $o"
done
kill $PID; wait $PID 2>/dev/null || true; PID=
(cd D && $M show f.txt) | cmp - A/ws/v/f.txt || fail "the served store does not hold what landed"
grep -q "injected=[1-9]" elog || fail "no EINTR reached the daemon"
echo "served checkout and landings under injected EINTR: ok ($(tally))"
echo PASS
