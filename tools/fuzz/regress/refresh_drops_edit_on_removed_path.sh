#!/bin/sh
# Regression: LOST USER BYTES.  `mochi refresh` DELETES a workspace file whose
# path main has removed, destroying the workspace's uncommitted edit to it.  It
# exits 0, says "keeping its edits", lists the path under "also changed", writes
# no conflict side, and `mochi conflicts` says "nothing to resolve".  The bytes
# are then in no file on the machine.
#
# The shape is the classic modify/delete: main removed a path, the workspace
# edited it.  Everything else about refresh refuses in that situation (a
# modify/modify refuses with `refresh refused: your edits conflict with main in
# PATH`); this one does not, because the path only shows up in `also changed`
# (`ch.filter (· ∉ based)` in spec/Mochi/Foot/RefreshResult.lean:290) and the
# workspace is then synced to `Agent.viewFilesAny st2 st2.headView`
# (`syncActs dir inp.files W`, :294), which does not have the path at all.
#
# Found by tools/fuzz/mochifuzz.py (seed 1012, 36 steps), shrunk to 6 ops, then
# written out by hand.  A second, independent instance came from seed 561.
# Usage: tools/fuzz/regress/refresh_drops_edit_on_removed_path.sh [MOCHI] [MOCHID]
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
printf 'p0\n' > S/src/p.txt
printf 'g0\n' > S/src/g.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd A  && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"
rm A/ws/a/p.txt                                     # main removes p.txt
(cd A && $M land --agent a --intent "a removes p.txt" a --remote $URL >/dev/null) || fail "land a"
printf 'B-KEEP-ME\n' > Bu/ws/b/p.txt                # b edits the same path, unlanded

out=$(cd Bu && $M refresh b --remote $URL 2>&1); rc=$?
echo "refresh exit=$rc"
echo "$out" | sed 's/^/  | /'
echo "b/p.txt after refresh: $(cat Bu/ws/b/p.txt 2>/dev/null || echo '<the file is gone>')"
echo "conflict sides: $(ls Bu/ws/b/.mochi/conflicts/ 2>/dev/null | tr '\n' ' ')<none>"
(cd Bu && $M conflicts --remote $URL 2>&1) | sed 's/^/  conflicts: /'

if grep -rq 'B-KEEP-ME' Bu S 2>/dev/null; then
  echo "ok: the workspace's bytes are still somewhere:"
  grep -rl 'B-KEEP-ME' Bu S | sed 's/^/  /'
  exit 0
fi
echo "REPRODUCED: refresh exited $rc saying \"keeping its edits\" and B-KEEP-ME is in no file anywhere"
exit 1
