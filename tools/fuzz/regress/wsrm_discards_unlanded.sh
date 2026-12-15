#!/bin/sh
# Regression: `mochi workspace rm` deletes a workspace holding unlanded edits with
# exit 0 and "removed workspace NAME", saying nothing about what it destroyed.
#
# Why this is a finding and not just "rm removes things": Mochi has already decided
# that unlanded edits are worth protecting, and says so in the command next door.
# `mochi workspace gc` (docs/disk.md section 3, spec/Mochi/Shell/Disk.lean:13-19)
# removes a CLEAN workspace by itself, but a workspace with "edits not on main" only
# loses its build outputs -- to remove it you must pass `--discard-unlanded`, and
# without it gc prints "kept (edits not on main, idle N days; land them, or
# --discard-unlanded)". `workspace rm`, which gc itself calls for the clean case, has
# no such guard: `.wsRm` is `[.rmtree (wsDir n), ...]`
# (spec/Mochi/Impl/Agent/Cli.lean:2632-2637) and never looks at the files.
#
# This check is deliberately agnostic about the fix. It passes if `workspace rm`
# either refuses, or names in its reply what it is about to destroy. It fails only
# on the current behaviour: a silent exit 0.
#
# Found by tools/fuzz/mochifuzz.py's second pass (a targeted probe, not a sweep).
# Usage: tools/fuzz/regress/wsrm_discards_unlanded.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
cd "$T" || exit 1
PORT=$((20000 + $$ % 20000)); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src A
printf 'g0\n' > S/src/g.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd A && $M workspace new rmme --base 1 --remote $URL >/dev/null 2>&1) || fail "ws"
printf 'RM-KEEP-ME\n' > A/ws/rmme/g.txt          # an edit that was never landed
(cd A && $M workspace status rmme --remote $URL) | sed 's/^/  status: /'

out=$(cd A && $M workspace rm rmme --remote $URL 2>&1); rc=$?
echo "workspace rm exit=$rc"
echo "$out" | sed 's/^/  | /'

if grep -rq 'RM-KEEP-ME' A S 2>/dev/null; then
  echo "ok: the bytes survive:"; grep -rl 'RM-KEEP-ME' A S | sed 's/^/  /'
  exit 0
fi
case "$out" in
  *g.txt*|*unlanded*|*"not on main"*|*discard*)
    echo "ok: the reply names what it destroyed"; exit 0 ;;
esac
echo "REPRODUCED: exit $rc removed a workspace with unlanded edits and said nothing about them"
exit 1
