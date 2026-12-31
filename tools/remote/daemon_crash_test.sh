#!/bin/sh
# Crash check of the long-running mochid (C18 daemon). An agent lands edits
# through `mochid serve`, retrying each until its reply arrives, while the
# daemon is SIGKILLed at random points and restarted. Checked:
#  (a) every acknowledged change is on the server, the store loads, and no
#      landing was made twice (one change per edit);
#  (b) the cache: at quiet points, the daemon's forge bundle and search
#      answers (from its in-memory snapshot, extended batch by batch) are
#      byte-identical to `mochi forge bundle` / `mochi search` replaying a copy
#      of the store files from scratch;
#  (c) restart rebuilds the same state: killed at a quiet point, the restarted
#      daemon answers exactly as before the kill.
# Usage: tools/remote/daemon_crash_test.sh [EDITS]   (after `lake build mochi mochid`; needs python3)
set -e
command -v python3 >/dev/null 2>&1 || { echo "FAIL: python3 is not on PATH, and this suite needs it (see C27-R-daemon-crash-flake); a suite that cannot run has NOT passed" >&2; exit 1; }
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
N=${1:-60}
T=$(mktemp -d); cd "$T"
DPID=; KPID=
cleanup() { [ -n "$KPID" ] && kill "$KPID" 2>/dev/null || true
  [ -n "$DPID" ] && kill -9 "$DPID" 2>/dev/null || true
  # KEEP_TMPDIR=1 keeps the store and the WHOLE daemon.log: `fail` prints only 15 lines of it,
  # which is not enough to diagnose an intermittent failure (C27-R-daemon-crash-flake).
  if [ -n "$KEEP_TMPDIR" ]; then echo "KEPT_TMPDIR=$T" >&2; else rm -rf "$T"; fi; }
trap cleanup EXIT
fail() { echo "FAIL: $1"; echo "--- daemon log:"; tail -15 "$T/daemon.log"; exit 1; }
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and this
# suite restarts its daemon 7-16 times, so a collision mid-run would have it checking a
# foreign store. Ask the kernel instead.
PORT=$(python3 "$R/tools/remote/free_port.py")
[ -n "$PORT" ] || { echo "FAIL: could not get a free port"; exit 1; }
URL=http://127.0.0.1:$PORT

mkdir S C src
printf 'def a():\n    return 1\n' > src/f.py
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$B/mochid" \
  --store "S" --source "src" --env "$T/genesis.env" >/dev/null || exit 1
. "$T/genesis.env"

start() {
  (cd S && exec "$B/mochid" serve --port $PORT) >> daemon.log 2>&1 & DPID=$!
  for w in $(seq 200); do
    curl -s -o /dev/null "$URL/api" 2>/dev/null && return 0
    sleep 0.05
  done
  # Say WHICH failure this is and how long it waited. The old message ended in a tail of
  # daemon.log, so in a one-line summary it read as the daemon's own startup line and was
  # indistinguishable from an assertion failure (C27-R-daemon-crash-flake).
  fail "the daemon did not answer $URL/api within 10s of 200 polls (startup budget, not an assertion); last daemon log lines: $(tail -3 daemon.log | tr '\n' '|')"
}
# the daemon's answers vs. a fresh replay of a copy of the files
compare() {
  rm -rf F; mkdir F; cp -R S/.mochi F/.mochi; rm -f F/.mochi/lock
  curl -sf "$URL/api/forge/bundle" > d.bundle || fail "daemon bundle"
  (cd F && $M forge bundle) > f.bundle || fail "fresh bundle"
  cmp -s d.bundle f.bundle || fail "cache differs from a fresh replay (forge bundle) $1"
  (cd C && $M search blame f.py --remote $URL) > d.search 2>&1 || true
  (cd F && $M search blame f.py) > f.search 2>&1 || true
  cmp -s d.search f.search || fail "cache differs from a fresh replay (search) $1"
}
start
(cd C && $M workspace new w --base head --remote $URL >/dev/null)

# kill and restart the daemon at random points, until told to stop
touch killing
(
  while [ -f killing ]; do
    r=$(od -An -N2 -tu2 /dev/urandom | tr -d ' ')
    sleep "$(awk -v r="$r" 'BEGIN { printf "%.3f", 0.2 + r / 50000 }')"
    [ -f killing ] || break
    [ -f pause ] && { sleep 0.05; continue; }
    pid=$(cat dpid 2>/dev/null) || continue
    kill -9 "$pid" 2>/dev/null && echo killed >> kills
  done
) & KPID=$!
echo $DPID > dpid

i=0; tries=0; quiet=0
cd C
while [ $i -lt $N ]; do
  i=$((i + 1))
  echo "# edit $i" >> ws/w/f.py
  k=0
  while :; do
    tries=$((tries + 1)); k=$((k + 1))
    [ $k -le 400 ] || fail "edit $i not acknowledged after 400 attempts: $out $(cat ../err)"
    # restart the daemon if the killer got it
    if ! kill -0 "$(cat ../dpid)" 2>/dev/null; then (cd .. && start && echo $DPID > dpid); fi
    set +e; out=$($M land w --json --remote $URL 2>../err); rc=$?; set -e
    case $rc in
      0|3) printf '%s' "$out" | python3 -c 'import json,sys; print(json.load(sys.stdin)["change"])' >> ../acked; break ;;
    esac
  done
  # every 10 edits: a quiet point (no kills): cache vs fresh replay, then kill, restart, same answers
  if [ $((i % 10)) = 0 ]; then
    cd ..; touch pause; sleep 0.6
    if ! kill -0 "$(cat dpid)" 2>/dev/null; then start; echo $DPID > dpid; fi
    compare "after edit $i"
    cp d.bundle before.bundle
    kill -9 "$(cat dpid)"; sleep 0.1; start; echo $DPID > dpid
    curl -sf "$URL/api/forge/bundle" > after.bundle || fail "bundle after restart"
    cmp -s before.bundle after.bundle || fail "restart did not rebuild the same state (edit $i)"
    quiet=$((quiet + 1))
    rm -f pause; cd C
  fi
done
cd ..
rm -f killing; kill $KPID 2>/dev/null || true; KPID=
sleep 0.2
kill -0 "$(cat dpid)" 2>/dev/null || { start; echo $DPID > dpid; }
compare "at the end"
# Human log output is a bounded presentation. JSON contains the complete
# history, so check durable membership and cardinality independently of its
# order, default limit, or text formatting.
(cd F && $M log --json) > store-log.json || fail "store does not load"
python3 - acked store-log.json "$N" <<'PY' || fail "durable acknowledgements differ"
import json, sys
from pathlib import Path
acked = [int(c) for c in Path(sys.argv[1]).read_text().split()]
rows = json.loads(Path(sys.argv[2]).read_text())["changes"]
landed = [r["id"] for r in rows if r["landed"]]
for c in acked:
    if c not in landed:
        raise SystemExit(f"acknowledged change {c} is missing")
if len(landed) != int(sys.argv[3]) + 1:
    raise SystemExit(f"{len(landed)} landed changes for {sys.argv[3]} edits: a landing was made twice")
if len(landed) != len(set(landed)):
    raise SystemExit("duplicate landed change ids")
PY
[ "$(sort -n acked | uniq | wc -l)" -eq $N ] || fail "two edits were acknowledged as one change"
r=$(grep -c land_retry S/.mochi/events.jsonl || true)
echo "PASS: $N edits, $tries attempts, $(wc -l < kills 2>/dev/null || echo 0) daemon kills, $r retries answered with the original change, $quiet quiet-point checks (cache = fresh replay; restart = same state); every acknowledged landing present, none twice"
