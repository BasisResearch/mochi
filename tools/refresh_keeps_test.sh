#!/bin/sh
# End-to-end check that `mochi refresh` keeps every byte the workspace holds
# (C27-R-refresh-drops-edit, found by tools/fuzz): a refresh that exits 0 must leave every
# workspace file either as the workspace had it, or replaced by main's bytes at a path main
# has, and must still remove a file the workspace never edited.
#
# Four cases in one refresh, each its own path:
#   p.txt  main removed it, the workspace edited it            -> kept, and named in the reply
#   r.txt  main renamed it to s.txt, the workspace edited it   -> kept, and named in the reply
#   c.txt  main removed it and RE-CREATED it, the workspace edited it -> kept (the re-created
#          file is a new key, so the workspace's edit can reach no file on main)
#   d.txt  main removed it, the workspace left it alone        -> removed (the sync still runs)
#   n.txt  the workspace created it, main never had it         -> kept (it lands as a new file)
#
# Before the fix the first two were DELETED with exit 0 and a reply saying "keeping its
# edits", and the bytes were in no file on the machine.
# Usage: tools/refresh_keeps_test.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] && [ -x "$D" ] || { echo "refresh keeps bytes: skipped (no binaries; lake build mochi mochid)"; exit 0; }
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
cd "$T" || exit 1
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src A Bu
printf 'p0\n' > S/src/p.txt
printf 'r0\n' > S/src/r.txt
printf 'd0\n' > S/src/d.txt
printf 'c0\n' > S/src/c.txt
printf 'g0\n' > S/src/g.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd A  && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"

# main: remove p.txt and d.txt, rename r.txt to s.txt
rm A/ws/a/p.txt A/ws/a/d.txt A/ws/a/c.txt
mv A/ws/a/r.txt A/ws/a/s.txt
(cd A && $M land --agent a --intent "a removes p.txt and d.txt, renames r.txt" a --remote $URL >/dev/null) || fail "land a"
# main then RE-CREATES c.txt, as a new key
printf 'c-again\n' > A/ws/a/c.txt
(cd A && $M land --agent a --intent "a re-creates c.txt" a --remote $URL >/dev/null) || fail "land a2"

# the workspace: unlanded edits at p.txt and r.txt, a new file, d.txt untouched
printf 'B-KEEP-P\n' > Bu/ws/b/p.txt
printf 'B-KEEP-R\n' > Bu/ws/b/r.txt
printf 'B-NEW\n'    > Bu/ws/b/n.txt
printf 'B-KEEP-C\n' > Bu/ws/b/c.txt

out=$(cd Bu && $M refresh b --remote $URL 2>&1); rc=$?
echo "$out" | sed 's/^/  | /'
[ "$rc" = 0 ] || fail "refresh exited $rc, not 0"

[ "$(cat Bu/ws/b/p.txt 2>/dev/null)" = "B-KEEP-P" ] || fail "p.txt: the workspace's edit at a path main removed is gone"
[ "$(cat Bu/ws/b/r.txt 2>/dev/null)" = "B-KEEP-R" ] || fail "r.txt: the workspace's edit at a path main renamed is gone"
[ "$(cat Bu/ws/b/n.txt 2>/dev/null)" = "B-NEW" ]    || fail "n.txt: the workspace's new file is gone"
[ "$(cat Bu/ws/b/c.txt 2>/dev/null)" = "B-KEEP-C" ] || fail "c.txt: the workspace's edit at a path main re-created was overwritten with main's file"
[ -e Bu/ws/b/d.txt ] && fail "d.txt: a file the workspace never edited was not removed by the sync"
[ -e Bu/ws/b/s.txt ] || fail "s.txt: main's renamed file was not written"
echo "$out" | grep -q "^kept: " || fail "the reply does not name the kept edits"
echo "$out" | grep -q "p.txt" || fail "the reply's kept line does not name p.txt"
echo "$out" | grep -q "r.txt" || fail "the reply's kept line does not name r.txt"
grep -rq 'B-KEEP-P' Bu || fail "B-KEEP-P is in no file"
grep -rq 'B-KEEP-R' Bu || fail "B-KEEP-R is in no file"
grep -rq 'B-KEEP-C' Bu || fail "B-KEEP-C is in no file"
echo "$out" | grep -q "c.txt" || fail "the reply's kept line does not name c.txt"

echo "refresh keeps bytes: ok"
