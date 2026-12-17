#!/bin/sh
# End-to-end check of C3's side-file half (Mochi/Remote/RefreshKeeps.lean,
# refresh_keeps_edit_or_side): where a refresh replaces a conflicted working file with one
# side, the bytes the workspace held are written to .mochi/conflicts/<name>.workspace-N
# FIRST (ResolveSides.add prepends them), so no byte of the user's is only in the old file.
#
# Two cases, which are the two things the binary really does with a conflicted path:
#   1. the workspace has an UNLANDED edit there: the refresh refuses (exit 3) and the file
#      still holds the workspace's bytes -- nothing is written at all (A, refusal_has_no_effect)
#   2. the workspace's file is the conflicted one and the sync overwrites it with a side:
#      the refresh exits 0 and <name>.workspace-N holds what the workspace had
# Usage: tools/refresh_sides_test.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] && [ -x "$D" ] || { echo "refresh sides: skipped (no binaries; lake build mochi mochid)"; exit 0; }
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
cd "$T" || exit 1
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src A Bu K
printf 'g0\n' > S/src/g.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd A  && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"
(cd K  && $M workspace new k --base 1 --remote $URL >/dev/null 2>&1) || fail "ws k"

# a and b edit g.txt from the same base: b's landing is flagged, g.txt is conflicted on main
printf 'g-from-a\n' > A/ws/a/g.txt
(cd A && $M land --agent a --intent "a edits g" a --remote $URL >/dev/null) || fail "land a"
printf 'g-from-b\n' > Bu/ws/b/g.txt
(cd Bu && $M land --agent b --intent "b edits g" b --remote $URL >/dev/null 2>&1) || true
(cd K && $M conflicts --remote $URL 2>&1) | grep -q "F1 conflicted file: g.txt" \
  || fail "the setup did not conflict g.txt"

# case 1: k holds an unlanded edit at the conflicted path
printf 'K-KEEP-G\n' > K/ws/k/g.txt
out1=$(cd K && $M refresh k --remote $URL 2>&1); rc1=$?
echo "$out1" | sed 's/^/  1| /'
[ "$(cat K/ws/k/g.txt)" = "K-KEEP-G" ] || fail "case 1: the workspace's edit at a conflicted path is gone"
[ "$rc1" = 0 ] && fail "case 1: the refresh exited 0 with main's conflict open"
[ -e K/ws/k/.mochi/conflicts ] && fail "case 1: a refused refresh wrote recovery data"

# case 2: b's own file is the conflicted one, and the sync replaces it with a side
had=$(cat Bu/ws/b/g.txt)
out2=$(cd Bu && $M refresh b --remote $URL 2>&1); rc2=$?
echo "$out2" | sed 's/^/  2| /'
[ "$rc2" = 0 ] || fail "case 2: refresh exited $rc2, not 0"
ls Bu/ws/b/.mochi/conflicts/g.txt.workspace-* >/dev/null 2>&1 \
  || fail "case 2: no g.txt.workspace-N copy of what the workspace held"
[ "$(cat Bu/ws/b/.mochi/conflicts/g.txt.workspace-*)" = "$had" ] \
  || fail "case 2: the workspace-N copy does not hold the bytes the workspace had"
grep -rq "$had" Bu/ws/b || fail "case 2: the bytes the workspace held are in no file"

echo "refresh sides: ok"
