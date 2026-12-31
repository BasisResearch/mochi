#!/bin/sh
# The daemon completes a missing flags cache right after it is ready, exactly as a full
# replay would write it. A restart reuses the saved table, a landing extends it, and no
# request replays the history.
. "$(dirname "$0")/fuzz/checked_store.sh"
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
checked_store "$M" . ../src || exit 2
for w in a b; do "$M" workspace new "$w" --base 1 >/dev/null; done
printf 'from a\n' > ws/a/f.txt
"$M" land --agent a a >/dev/null
printf 'from b\n' > ws/b/f.txt
stale_proposal "$M" . b f.txt
[ ! -e .mochi-flags ] || fail 'local seed unexpectedly warmed daemon cache'
# serve LOG: start the daemon and wait until it listens
serve() {
  PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
  (cd "$T/S" && exec "$D" serve --plan-pool 1 --port "$PORT") > "$T/daemon.log" 2>&1 & PID=$!
  i=0
  while [ "$i" -lt 600 ]; do
    grep -q 'ready on' "$T/daemon.log" && break
    kill -0 "$PID" 2>/dev/null || fail 'daemon exited before ready'
    sleep .05; i=$((i+1))
  done
  grep -q 'ready on' "$T/daemon.log" || fail 'daemon not ready'
  awk '/ready on/{found=1;exit} /ready/{bad=1} END{exit bad || !found}' "$T/daemon.log" || fail 'a pre-listen log impersonated readiness'
}
stop() { kill "$PID"; wait "$PID" 2>/dev/null || true; PID=; }
# the table a full replay of the store writes, against the one the daemon keeps
exact() {
  rm -rf "$T/reference/.mochi" "$T/reference/.mochi-flags"; mkdir "$T/reference/.mochi"
  cp "$T/S/.mochi/objects" "$T/S/.mochi/log" "$T/reference/.mochi/"
  (cd "$T/reference" && "$D" flags-table) > "$T/reference.log" 2>&1 || fail 'reference replay'
  i=0
  while [ "$i" -lt 200 ]; do
    cmp -s "$T/S/.mochi-flags" "$T/reference/.mochi-flags" && return
    sleep .05; i=$((i+1))
  done
  fail "$1: flags table differs from reference replay"
}
refresh_ok() {
  (cd "$T/C" && "$M" refresh check --json --remote "$URL") > "$T/refresh.json" || fail "$1: refresh"
  python3 - "$T/refresh.json" <<'PY'
import json,sys
r=json.load(open(sys.argv[1]));assert r.get('ok') is True and r.get('exit')==0,r
PY
}
no_replay() { ! grep -Eq 'flags table: (loaded compatibility|replayed compatibility|derived from loaded snapshot)' "$T/daemon.log" || fail "$1: request rebuilt flags"; }

# cold: one warmup, after ready, and the exact table
serve
(cd "$T/C" && "$M" workspace new check --base head --remote "$URL" >/dev/null)
refresh_ok cold
exact cold
[ "$(grep -c 'flags table: warmup .*installed=true' "$T/daemon.log")" = 1 ] || fail 'cold table was not installed once'
no_replay cold
stop
cp "$T/S/.mochi-flags" "$T/saved.flags"

# warm: the saved table is read back, not computed again
serve
refresh_ok warm
grep -q 'flags table: warming publication' "$T/daemon.log" && fail 'warm boot rebuilt saved flags'
cmp "$T/S/.mochi-flags" "$T/saved.flags" || fail 'warm boot changed the saved table'
no_replay warm
# a landing extends it
echo more > "$T/C/ws/check/g.txt"
(cd "$T/C" && "$M" land check --remote "$URL" >/dev/null) || fail 'land through the warm daemon'
refresh_ok extended
exact extended
no_replay extended
stop
echo 'flags table: cold after ready, warm and extended by a landing; exact rows, no request replay; mismatches 0'
