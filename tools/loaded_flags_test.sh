#!/bin/sh
# A missing flags cache must be complete before the loaded daemon listens,
# including above the shared-row boot threshold and with non-clean rows.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
M=$R/spec/.lake/build/bin/mochi; D=$R/spec/.lake/build/bin/mochid
T=$(mktemp -d); PID=
cleanup() {
  if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || true; wait "$PID" 2>/dev/null || true; fi
  rm -rf "$T"
}
trap cleanup EXIT
fail() { echo "FAIL: $*"; [ ! -f "$T/daemon.log" ] || tail -30 "$T/daemon.log"; exit 1; }
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHID_FOOTPRINT MOCHI_FOOTPRINT MOCHI_MAPPED
export LEAN_NUM_THREADS=6 MOCHI_TEST_EXPORT=0
mkdir -p "$T/S" "$T/src" "$T/reference/.mochi" "$T/C"
printf 'base\n' > "$T/src/f.txt"
cd "$T/S"
"$M" init >/dev/null
"$M" snapshot --agent setup ../src >/dev/null
for w in a b; do "$M" workspace new "$w" --base 1 >/dev/null; done
printf 'from a\n' > ws/a/f.txt
"$M" land --agent a a >/dev/null
printf 'from b\n' > ws/b/f.txt
set +e; "$M" land --agent b b >/dev/null 2>&1; rc=$?; set -e
[ "$rc" = 0 ] || [ "$rc" = 3 ] || fail "concurrent fixture land exit $rc"
cp .mochi/objects .mochi/log "$T/reference/.mochi/"
(cd "$T/reference" && "$D" flags-table) > "$T/reference.log" 2>&1
[ "$(wc -l < "$T/reference/.mochi-flags")" -gt 1 ] || fail 'non-clean fixture is vacuous'
[ ! -e .mochi-flags ] || fail 'local seed unexpectedly warmed daemon cache'
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
"$D" serve --no-mapped --hot --boot-rows-max 0 --plan-pool 1 --port "$PORT" > "$T/daemon.log" 2>&1 & PID=$!
i=0
while [ "$i" -lt 600 ]; do
  grep -q 'ready on' "$T/daemon.log" && break
  kill -0 "$PID" 2>/dev/null || fail 'daemon exited before ready'
  sleep .05; i=$((i+1))
done
grep -q 'ready on' "$T/daemon.log" || fail 'daemon not ready'
awk '/ready on/{found=1;exit} /ready/{bad=1} END{exit bad || !found}' "$T/daemon.log" || fail 'a pre-listen log impersonated readiness'
grep -q 'boot flags: complete=true' "$T/daemon.log" || fail 'flags not ready before listen'
grep -q 'flags table: derived from loaded snapshot' "$T/daemon.log" || fail 'cold table used a second loaded replay'
cmp .mochi-flags "$T/reference/.mochi-flags" || fail 'complete flags table differs from reference replay'
cp .mochi-flags "$T/at-ready.flags"
cd "$T/C"
"$M" workspace new check --base head --remote "$URL" >/dev/null
"$M" refresh check --json --remote "$URL" > "$T/refresh.json"
python3 - "$T/refresh.json" <<'PY'
import json,sys
r=json.load(open(sys.argv[1]));assert r.get('ok') is True and r.get('exit')==0,r
PY
# Every request after listen uses the installed table or its cheap extension.
awk '/ready on/{seen=1;next} seen && /flags table: (loaded compatibility|replayed compatibility|derived from loaded snapshot)/{bad=1} END{exit bad}' "$T/daemon.log" || fail 'request rebuilt flags'
# Default startup must also finish a cold table and reuse a warm one. The
# published state stays the same when boot omits the incremental row replay.
kill "$PID"; wait "$PID" 2>/dev/null || true; PID=
mv "$T/daemon.log" "$T/forced-cold.log"
# The head checkout above may land a merge. Pin the new exact log before
# comparing the next boot, rather than comparing different store generations.
cd "$T/S"
cp .mochi/objects .mochi/log "$T/reference/.mochi/"
(cd "$T/reference" && "$D" flags-table) > "$T/reference-next.log" 2>&1
for mode in cold warm seeded; do
  cd "$T/S"
  if [ "$mode" = cold ] || [ "$mode" = seeded ]; then rm .mochi-flags; fi
  set --
  if [ "$mode" = seeded ]; then set -- --boot-rows-max 1000000; fi
  PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
  "$D" serve --no-mapped --hot --plan-pool 1 --port "$PORT" "$@" > "$T/daemon.log" 2>&1 & PID=$!
  i=0
  while [ "$i" -lt 600 ]; do
    grep -q 'ready on' "$T/daemon.log" && break
    kill -0 "$PID" 2>/dev/null || fail "default $mode boot exited"
    sleep .05; i=$((i+1))
  done
  grep -q 'ready on' "$T/daemon.log" || fail "default $mode boot not ready"
  awk '/ready on/{found=1;exit} /ready/{bad=1} END{exit bad || !found}' "$T/daemon.log" || fail 'premature readiness'
  if [ "$mode" = seeded ]; then
    grep -q 'flags table: shared boot replay' "$T/daemon.log" || fail 'explicit row-budget override ignored'
  else
    grep -q 'boot: clean arrays, shared state replay' "$T/daemon.log" || fail 'default boot used old row replay'
  fi
  grep -q 'boot flags: complete=true' "$T/daemon.log" || fail "default $mode flags missing before listen"
  if [ "$mode" = warm ]; then
    grep -q 'flags table: loaded from' "$T/daemon.log" || fail 'warm boot rebuilt saved flags'
    if grep -q 'flags table: derived from loaded snapshot' "$T/daemon.log"; then fail 'warm table was replayed'; fi
  fi
  cmp .mochi-flags "$T/reference/.mochi-flags" || fail "default $mode flags differ"
  cd "$T/C"
  "$M" refresh check --json --remote "$URL" > "$T/refresh-$mode.json"
  python3 - "$T/refresh-$mode.json" <<'PY'
import json,sys
r=json.load(open(sys.argv[1]));assert r.get('ok') is True and r.get('exit')==0,r
PY
  awk '/ready on/{seen=1;next} seen && /flags table: (loaded compatibility|replayed compatibility|derived from loaded snapshot)/{bad=1} END{exit bad}' "$T/daemon.log" || fail "default $mode request rebuilt flags"
  kill "$PID"; wait "$PID" 2>/dev/null || true; PID=
  mv "$T/daemon.log" "$T/default-$mode.log"
done
echo 'loaded boot/flags: forced cold, default cold/warm and explicit seeded; exact rows before listen, no request replay; mismatches 0'
