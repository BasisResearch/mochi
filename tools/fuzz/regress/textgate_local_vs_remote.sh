#!/bin/sh
# Regression: the Lean text gate makes `mochi land` answer differently locally and
# over --remote, for the same workspace and the same bytes.
#
#   local : exit 0, "change 2 landed / flags: clean", and `mochi obligations` then
#           lists the obligation
#   remote: exit 1, "refused: Lean text gate: D.lean contains a token forbidden by
#           tools/no_sorry_text.py"
#
# Three things fall out, and they are one mechanism (spec/Mochi/Remote/TextGate.lean):
#
#  1. `finding` is `if checked cmd then filesFinding inp.files` — `inp.files` is the
#     WHOLE workspace, not the change's files, so a landing of an unrelated edit is
#     refused because of a file the change never touched. This script checks that too.
#  2. The gate exists only in Mochi.Remote, so the local CLI has none, and
#     tools/remote_test.sh's discipline ("the same agent workflow run locally and
#     remotely must print the same output, exit with the same codes") does not hold
#     for this command — remote_test simply never drives a sorry-bearing land
#     through `both`.
#  3. docs/design.md P6 says "A change may land with `sorry`s. Each one is a tracked
#     obligation ... that the forge queues for prover agents". Over --remote no such
#     change can land, so the obligation queue can never become non-empty on a served
#     store, and `claim`/`release` have nothing to claim.
#
# Which of those is intended is Kiran's call: her rule is that main carries no sorry
# text, and a server that enforces it is the point. The report (coord/C27-R-fuzz.md)
# states it as a contradiction between the gate and P6, not as a bug in the gate.
#
# Found by tools/fuzz/mochifuzz.py's second pass, the hard way: a fixture carrying a
# sorry-bearing .lean file made every one of 1,048 land attempts across 160 seeds
# refuse, and the sweep still reported PASS.
# Usage: tools/fuzz/regress/textgate_local_vs_remote.sh [MOCHI] [MOCHID]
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
TOK="so""rry"                       # not the literal token, so this file is not itself flagged

mkdir -p L/src S/src C
printf 'g0\n' > L/src/g.txt
cp -R L/src/. S/src/
(cd L && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed L"
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed S"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd L && $M workspace new a --base 1 >/dev/null 2>&1) || fail "ws L"
(cd C && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "ws C"
printf 'theorem one : 1 = 1 := by %s\n' "$TOK" > L/ws/a/D.lean
printf 'theorem one : 1 = 1 := by %s\n' "$TOK" > C/ws/a/D.lean

lo=$(cd L && $M land --agent a --intent "a sorry" a 2>&1); lrc=$?
ro=$(cd C && $M land --agent a --intent "a sorry" a --remote $URL 2>&1); rrc=$?
echo "local  exit=$lrc"; echo "$lo" | sed 's/^/  | /'
echo "remote exit=$rrc"; echo "$ro" | sed 's/^/  | /'
echo "obligations, locally:"; (cd L && $M obligations 2>&1) | sed 's/^/  | /'

# the unrelated-edit half: g.txt only, D.lean untouched by the change
printf 'g0\nunrelated\n' > C/ws/a/g.txt
uo=$(cd C && $M land --agent a --intent "unrelated edit" a --remote $URL 2>&1); urc=$?
echo "remote land of an unrelated edit, exit=$urc"; echo "$uo" | sed 's/^/  | /'

bad=0
if [ "$lrc" != "$rrc" ]; then
  echo "REPRODUCED: the same land exits $lrc locally and $rrc over --remote"
  bad=1
fi
case "$uo" in *"text gate"*)
  echo "REPRODUCED: a landing of g.txt was refused for D.lean, which it does not touch"
  bad=1 ;;
esac
[ "$bad" = 0 ] && echo "ok: local and remote agree, and the gate is over the change"
exit $bad
