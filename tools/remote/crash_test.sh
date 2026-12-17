#!/bin/sh
# Crash check of C18: mochid processes are killed (SIGKILL) at random points
# while an agent lands remotely, retrying each landing until its reply
# arrives. Every landing whose reply reached the client (exit 0 or 3, with its
# change id) must be on the server afterwards, the store must load, and no
# landing may be made twice: a retry after a kill between the durable append
# and the reply returns the original change (land_twice), so the log holds
# exactly one change per edit. A kill keeps the page cache, so this checks the ordering of
# the reply after the acknowledgement (deliver_acked); power loss is the
# proof's (reply_survives, from t10).
# Usage: tools/remote/crash_test.sh [ROUNDS]   (after `lake build mochi mochid`)
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
N=${1:-60}
T=$(mktemp -d); cd "$T"
PID=; trap '[ -n "$PID" ] && kill $PID; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
mkdir S C src; echo 0 > src/f.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup ../src >/dev/null)
python3 "$R/tools/remote/inetd.py" "$B/mochid" "$T/S" $PORT 0.8 0.03 > inetd.log 2>&1 & PID=$!
for i in $(seq 50); do grep -q ready inetd.log 2>/dev/null && break; sleep 0.1; done
cd C
until $M workspace new w --base head --remote $URL >/dev/null 2>&1; do rm -rf ws/w; done
acked=0; i=0; tries=0
while [ $i -lt $N ]; do
  i=$((i + 1))
  echo "line $i" >> ws/w/f.txt
  k=0
  while :; do
    tries=$((tries + 1)); k=$((k + 1))
    [ $k -le 400 ] || fail "edit $i not acknowledged after 400 attempts; last: $out $(cat ../err)"
    set +e; out=$($M land w --json --remote $URL 2>../err); rc=$?; set -e
    case $rc in
      0|3) c=$(printf '%s' "$out" | python3 -c 'import json,sys; print(json.load(sys.stdin)["change"])')
           echo $c >> ../acked; acked=$((acked + 1)); break ;;
      *) ;;
    esac
  done
done
kill $PID; PID=
cd ../S
# The human log is a bounded presentation; the JSON history is complete.
$M log --json > ../store-log.json || fail "store does not load after the kills"
python3 - ../acked ../store-log.json "$N" <<'PY_CHECK' || fail "durable acknowledgements differ"
import json, sys
from pathlib import Path
acked = [int(c) for c in Path(sys.argv[1]).read_text().split()]
rows = json.loads(Path(sys.argv[2]).read_text())["changes"]
landed = [row["id"] for row in rows if row["landed"]]
for change in acked:
    if change not in landed:
        raise SystemExit(f"acknowledged change {change} is missing")
if len(landed) != int(sys.argv[3]) + 1:
    raise SystemExit(f"{len(landed)} landed changes for {sys.argv[3]} edits: a landing was made twice")
if len(landed) != len(set(landed)):
    raise SystemExit("duplicate landed change ids")
PY_CHECK
[ "$(sort -n ../acked | uniq | wc -l)" -eq $N ] || fail "two edits were acknowledged as one change"
r=$(grep -c land_retry .mochi/events.jsonl || true)
echo "PASS: $N edits, $tries attempts, $(grep -c killed ../inetd.log) mochid processes killed, $r retries answered with the original change; every acknowledged landing is on the server, none twice"
