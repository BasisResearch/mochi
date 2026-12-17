#!/bin/sh
# Regression: LOST USER BYTES WITH NO WARNING AT ALL. The same family as
# C27-R-refresh-drops-edit-recreated, by a route whose reply names nothing.
#
# main renames a path away and back (or removes it and re-creates it with the SAME
# bytes). A workspace holding an unlanded edit to it loses the edit to `mochi refresh`,
# which exits 0, says "keeping its edits", and -- unlike the re-created case -- does
# NOT list the path under "also changed", because main's bytes at that path are
# unchanged from the workspace's base. The whole reply is:
#
#   workspace b moved from change 1 to change 3, keeping its edits
#
# and the edit is gone. There is nothing in the reply to check.
#
# This matters for the interim fleet mitigation ("check any edited path listed under
# 'also changed' after every refresh"): it does not cover this route. Only a
# before/after comparison of the workspace does.
#
# Three routes measured, all on head binaries at base 1371, all exit 0, all LOST:
#   remove + re-create with NEW bytes   -> "also changed: f.txt"   (has a tell)
#   remove + re-create with SAME bytes  -> no mention of f.txt     (no tell)
#   rename away and back                -> no mention of f.txt     (no tell)
#
# Found by tools/fuzz/mochifuzz.py --churn, the arm the lead asked for after the
# re-created half: 6 of 6 seeds lost bytes, as early as step 7, across
# remove_recreate, rename_back and rename_cycle.
# Usage: tools/fuzz/regress/refresh_drops_edit_silently_on_rename_back.sh [MOCHI] [MOCHID]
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
printf 'B-KEEP-ME\n' > Bu/ws/b/f.txt                  # b's unlanded edit
mv A/ws/a/f.txt A/ws/a/q.txt                          # main renames it away
(cd A && $M land --agent a --intent "a renames f.txt to q.txt" a --remote $URL >/dev/null) ||
  fail "land 1"
mv A/ws/a/q.txt A/ws/a/f.txt                          # and back
(cd A && $M land --agent a --intent "a renames q.txt back to f.txt" a --remote $URL >/dev/null) ||
  fail "land 2"

out=$(cd Bu && $M refresh b --remote $URL 2>&1); rc=$?
echo "refresh exit=$rc"
echo "$out" | sed 's/^/  | /'
echo "b/f.txt after refresh: $(cat Bu/ws/b/f.txt 2>/dev/null || echo '<the file is gone>')"
case "$out" in
  *"also changed"*) echo "note: this reply DOES name a changed path" ;;
  *) echo "note: the reply names no changed path at all" ;;
esac

if grep -rq 'B-KEEP-ME' Bu S 2>/dev/null; then
  echo "ok: the workspace's bytes are still somewhere:"
  grep -rl 'B-KEEP-ME' Bu S | sed 's/^/  /'
  exit 0
fi
echo "REPRODUCED: refresh exited $rc, named nothing, and B-KEEP-ME is in no file anywhere"
exit 1
