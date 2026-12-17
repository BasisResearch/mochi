#!/bin/sh
# Regression: LOST USER BYTES, the RE-CREATED half of C27-R-refresh-drops-edit.
#
# 1335 fixed the case where main REMOVED a path under a workspace holding an unlanded
# edit to it (tools/fuzz/regress/refresh_drops_edit_on_removed_path.sh now passes).
# This is the other half of the same sentence: main removes the path and then
# RE-CREATES it. `mochi refresh` exits 0, prints "keeping its edits" with the path
# under "also changed", writes no conflict side, and replaces the workspace's file with
# main's new one. The workspace's bytes are then in no file on the machine.
#
#   b/f.txt before refresh: B-KEEP-ME
#   refresh exit=0
#     | workspace b moved from change 1 to change 3, keeping its edits
#     | also changed: f.txt
#   b/f.txt after  refresh: f-again
#
# `land` already has the guard for BOTH halves, and says so in as many words:
#   "dropped: your edits to p.txt are in no file on main: another landing removed or
#    re-created it without them; they are open as F4 (mochi conflicts)"
# so the statement to fix `refresh` against already exists on the landing path.
#
# Why the re-created half escapes the conflict gate: the re-created file is a new key,
# not the one the workspace's base holds, so nothing relates the workspace's edit to
# main's file. The path reaches neither `r.conflicts` nor `shown` but only `others`
# ("also changed"), and `syncActs dir inp.files (Agent.viewFilesAny st2 st2.headView)`
# then writes main's version over it (spec/Mochi/Foot/RefreshResult.lean).
#
# Found by tools/fuzz/mochifuzz.py on head binaries built at base 1371 (seed 40138,
# 52 steps, shrunk to 8), after the removed half had been fixed and the sweeps were
# re-run with no allowances.
# Usage: tools/fuzz/regress/refresh_drops_edit_on_recreated_path.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
cd "$T" || exit 1
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src A Bu
printf 'f0\n' > S/src/f.txt
printf 'g0\n' > S/src/g.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd A  && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"
rm A/ws/a/f.txt
(cd A && $M land --agent a --intent "a removes f.txt" a --remote $URL >/dev/null) || fail "land 1"
printf 'B-KEEP-ME\n' > Bu/ws/b/f.txt                 # b's unlanded edit to the original
printf 'f-again\n' > A/ws/a/f.txt
(cd A && $M land --agent a --intent "a re-creates f.txt" a --remote $URL >/dev/null) || fail "land 2"

out=$(cd Bu && $M refresh b --remote $URL 2>&1); rc=$?
echo "refresh exit=$rc"
echo "$out" | sed 's/^/  | /'
echo "b/f.txt after refresh: $(cat Bu/ws/b/f.txt 2>/dev/null || echo '<the file is gone>')"
echo "conflict sides: $(ls Bu/ws/b/.mochi/conflicts/ 2>/dev/null | tr '\n' ' ')<none>"

if grep -rq 'B-KEEP-ME' Bu S 2>/dev/null; then
  echo "ok: the workspace's bytes are still somewhere:"
  grep -rl 'B-KEEP-ME' Bu S | sed 's/^/  /'
  exit 0
fi
echo "REPRODUCED: refresh exited $rc saying \"keeping its edits\" and B-KEEP-ME is in no file anywhere"
exit 1
