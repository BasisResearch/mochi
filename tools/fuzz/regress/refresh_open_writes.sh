#!/bin/sh
# Regression: `mochi refresh` exits 4 saying "your workspace is unchanged" and
# has already appended a merge change to main.
#
# This is the sharper half of the refresh finding, because the model has a
# THEOREM for it: `Cli.refresh_open` (spec/Mochi/Impl/Agent/CliProof.lean:561)
# proves that a `refreshOn` which exits 4 only prints -- "no workspace file, no
# base, no event, no store write".  The theorem is true.  The command is not:
# `refreshActs` (spec/Mochi/Impl/Agent/Cli.lean:2544) is
#
#     let a1 := Fast.run (.mergeHeads (wsId ws) "merge heads") o l []
#     ... noOut json a1 ++ refreshOn inp json ws d1.objs d1.log st1 n ...
#
# so on a `main` with more than one head the append `a1` is in the batch before
# `refreshOn` is ever reached, and stays there whatever `refreshOn` answers.
# The proved unit is `refreshOn`; the command is `refreshActs`.
#
# Found by tools/fuzz/mochifuzz.py.
# Usage: tools/fuzz/regress/refresh_open_writes.sh [MOCHI] [MOCHID]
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

mkdir -p S/src A Bu Cu
printf 'f1\nf2\n' > S/src/f.txt
printf 'g1\n' > S/src/g.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

# a and b both change f.txt from base 1: b's landing is flagged, main keeps an
# open file conflict that nobody else made, and main has two heads
(cd A  && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"
printf 'f1\nfrom-a\n' > A/ws/a/f.txt
printf 'f1\nfrom-b\n' > Bu/ws/b/f.txt
printf 'f.txt\n' > Bu/ws/b/.mochi/reads
(cd A  && $M land --agent a --intent "a changes f" a --remote $URL >/dev/null) || fail "land a"
(cd Bu && $M land --agent b --intent "b changes f" b --remote $URL >/dev/null 2>&1)
(cd A && $M conflicts --remote $URL) | grep -q "conflicted file" || fail "no open file conflict on main"

# c holds its own edits and asks to be refreshed onto that main
(cd Cu && $M workspace new c --base 1 --remote $URL >/dev/null 2>&1) || fail "ws c"
printf 'g1\nfrom-c\n' > Cu/ws/c/g.txt

before=$(wc -c < S/.mochi/objects); beforelog=$(wc -c < S/.mochi/log)
out=$(cd Cu && $M refresh c --remote $URL 2>&1); rc=$?
after=$(wc -c < S/.mochi/objects); afterlog=$(wc -c < S/.mochi/log)

echo "refresh exit=$rc"
echo "$out" | sed 's/^/  | /'
echo "objects $before -> $after B, log $beforelog -> $afterlog B"

[ "$rc" = 4 ] || fail "expected exit 4 (refuseOpen), got $rc; fixture no longer reproduces"
case "$out" in *"your workspace is unchanged"*) ;;
  *) fail "the reply does not claim the workspace is unchanged; fixture drifted" ;; esac
if [ "$before" != "$after" ] || [ "$beforelog" != "$afterlog" ]; then
  echo "REPRODUCED: exit 4 with \"your workspace is unchanged\" appended to the store"
  exit 1
fi
echo "ok: the exit-4 refusal changed nothing"
exit 0
