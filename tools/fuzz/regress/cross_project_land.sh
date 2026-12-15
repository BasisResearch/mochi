#!/bin/sh
# Regression: a workspace belonging to project ONE, pointed at project TWO's URL,
# LANDS PROJECT ONE'S WHOLE TREE INTO PROJECT TWO. Exit 0, "flags: clean", and
# project two's main is replaced: its own files are removed and project one's added.
#
#   workspace .mochi/remote = http://127.0.0.1:<project one>
#   $ mochi workspace status w --json --remote <project TWO>
#     {"ok":true,"workspace":"w","base":1,"clean":false,"changed":[],
#      "added":["a.txt","b.txt"],"removed":["p2only.txt"],"exit":0}
#   $ mochi land --agent x --intent "wrong project" w --remote <project TWO>
#     change 2 submitted / change 2 landed / flags: clean
#   project two's main now holds a.txt and b.txt, and p2only.txt is gone.
#
# The client has what it needs to refuse: the workspace records its own project in
# ws/NAME/.mochi/remote, and the base number it carries means a different change in
# every project. Nothing compares them, so one mistyped or mis-defaulted --remote
# replaces a whole project's main with another project's content, with a reply that
# says "clean".
#
# Note on blast radius: the mirror guard landed as C27-R-mirror-guard WOULD stop this
# reaching GitHub -- the export drops more than a fifth of the branch's paths, so
# mochi-github-sync refuses and logs instead of pushing. That is a backstop, not a fix.
#
# Found by tools/fuzz/mochifuzz.py --projects (the arm for a second project on the same
# box), seed 130004, on head 1521.
# Usage: tools/fuzz/regress/cross_project_land.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); Q1=; Q2=
cleanup() { [ -n "$Q1" ] && kill "$Q1" 2>/dev/null; [ -n "$Q2" ] && kill "$Q2" 2>/dev/null; rm -rf "$T"; }
trap cleanup EXIT
cd "$T" || exit 1
P1=$((20000 + $$ % 10000)); P2=$((30000 + $$ % 10000))
U1=http://127.0.0.1:$P1; U2=http://127.0.0.1:$P2
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S1/src S2/src A
printf 'one\n' > S1/src/a.txt
printf 'one-b\n' > S1/src/b.txt
printf 'PROJECT-TWO-ONLY\n' > S2/src/p2only.txt
(cd S1 && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed 1"
(cd S2 && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed 2"
echo tok > token; export MOCHI_TOKEN=tok
(cd S1 && exec "$D" serve --port $P1 --token-file ../token) > s1.log 2>&1 & Q1=$!
(cd S2 && exec "$D" serve --port $P2 --token-file ../token) > s2.log 2>&1 & Q2=$!
i=0; while [ $i -lt 300 ]; do
  curl -s -o /dev/null "$U1/api" 2>/dev/null && curl -s -o /dev/null "$U2/api" 2>/dev/null && break
  i=$((i+1)); sleep 0.05
done

(cd A && $M workspace new w --base 1 --remote $U1 >/dev/null 2>&1) || fail "ws"
[ "$(cat A/ws/w/.mochi/remote)" = "$U1" ] || fail "the workspace does not record its project"
printf 'one\nEDITED\n' > A/ws/w/a.txt

before2=$(cd S2 && cksum .mochi/objects .mochi/log)
out=$(cd A && $M land --agent x --intent "wrong project" w --remote $U2 2>&1); rc=$?
echo "land of project one's workspace against project two: exit=$rc"
echo "$out" | sed 's/^/  | /' | head -4
after2=$(cd S2 && cksum .mochi/objects .mochi/log)
echo "project two's main now:"
(cd A && $M show --remote $U2 2>/dev/null || true) | sed 's/^/  /'

if [ "$before2" = "$after2" ]; then
  echo "ok: project two's store is unchanged"
  exit 0
fi
case "$out" in *refus*|*"wrong project"*"not"*) ;; esac
echo "REPRODUCED: exit $rc landed project one's tree into project two; its store changed"
exit 1
