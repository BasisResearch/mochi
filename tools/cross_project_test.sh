#!/bin/sh
# C27-R-cross-project-land, as a gate. A workspace recorded against one project and
# then given another project's --remote used to LAND ITS WHOLE TREE INTO THAT PROJECT:
# exit 0, "flags: clean", and the target's main replaced -- its own files removed and
# the source's added. With two projects on one box (mochi beside cove) one mistyped
# --remote replaced a whole project's main and called it clean.
#
# Found by tools/fuzz/mochifuzz.py --projects, seed 130004, head 1521; fuzz's standalone
# reproduction is tools/fuzz/regress/cross_project_land.sh. This is the gate version: it
# checks all three things the fix has to get right, not only the refusal.
#
#   1 REFUSES  a write aimed at another project, and the target's store is untouched.
#   2 ALLOWS   an ordinary same-project land, so the guard costs nothing in normal use.
#   3 REFUSES  server-side, for a client too old to carry the guard: a base the target
#             project never had is refused even with --project-override.
#   4 ALLOWS   it with --project-override, so one project reached two ways is not fatal.
#
# 1 and 4 together are what makes this non-vacuous: 4 shows the land DOES go through when
# the guard is told to stand down, so 1 is not passing because the land was impossible.
#
# Usage: tools/cross_project_test.sh   (after `lake build mochi mochid`)
set -u
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
M=$B/mochi; D=$B/mochid
[ -x "$M" ] && [ -x "$D" ] || { echo "FAIL: build mochi and mochid first (lake build mochi mochid)"; exit 1; }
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
[ $i -lt 300 ] || fail "the daemons did not start"

(cd A && $M workspace new w --base 1 --remote $U1 >/dev/null 2>&1) || fail "workspace new"
[ "$(cat A/ws/w/.mochi/remote)" = "$U1" ] || fail "the workspace does not record its project"
printf 'one\nEDITED\n' > A/ws/w/a.txt

# 1: refused, and project two is untouched
before2=$(cd S2 && cksum .mochi/objects .mochi/log)
out=$(cd A && $M land --agent x --intent "wrong project" w --remote $U2 2>&1); rc=$?
after2=$(cd S2 && cksum .mochi/objects .mochi/log)
[ "$before2" = "$after2" ] || fail "project two's store CHANGED: a cross-project land still lands"
[ "$rc" != "0" ] || fail "a cross-project land exited 0 (it must refuse)"
case "$out" in *refused*) ;; *) fail "no refusal in the reply: $out" ;; esac
case "$out" in *"$U1"*) ;; *) fail "the refusal does not name the workspace's own project" ;; esac
echo "  1 refused a cross-project land (exit $rc), target store byte-identical"

# 2: an ordinary same-project land is unaffected
(cd A && $M workspace new w2 --base 1 --remote $U1 >/dev/null 2>&1) || fail "workspace new 2"
printf 'one\nSAME PROJECT\n' > A/ws/w2/a.txt
out3=$(cd A && $M land --agent x --intent "same project" w2 --remote $U1 2>&1); rc3=$?
[ "$rc3" = "0" ] || fail "a same-project land was refused: exit $rc3: $out3"
echo "  2 same-project land still lands (exit $rc3), the guard costs nothing in normal use"

# 3: the SERVER's own backstop, for a client too old to carry the guard. A base the
# target project has never had is refused inside `doSnapshot` ("change N has not
# landed"), which `landStore_refusal_replyOnly` proves is the reply alone -- so even
# --project-override cannot land a workspace whose base is not in that project.
(cd A && $M workspace new w3 --base 2 --remote $U1 >/dev/null 2>&1) || fail "workspace new 3 (base 2 of project one)"
printf 'one\nOLD CLIENT\n' > A/ws/w3/a.txt
before2c=$(cd S2 && cksum .mochi/objects .mochi/log)
out4=$(cd A && $M land --agent x --intent "old client" w3 --remote $U2 --project-override 2>&1); rc4=$?
after2c=$(cd S2 && cksum .mochi/objects .mochi/log)
[ "$before2c" = "$after2c" ] || fail "the server let a base it never had land: project two's store changed"
[ "$rc4" != "0" ] || fail "a base not in the target's history exited 0"
echo "  3 server refuses a base the project never had (exit $rc4) even with --project-override"

# 4: the override gets past it, so one project reached two ways is not fatal
before2d=$(cd S2 && cksum .mochi/objects .mochi/log)
out2=$(cd A && $M land --agent x --intent "override" w --remote $U2 --project-override 2>&1); rc2=$?
[ "$rc2" = "0" ] || fail "--project-override did not get past the guard: exit $rc2: $out2"
after2b=$(cd S2 && cksum .mochi/objects .mochi/log)
[ "$before2d" != "$after2b" ] || fail "--project-override was accepted but nothing landed"
echo "  4 --project-override lands (exit $rc2), so the escape hatch works"

# 5: READS refuse too. A confident wrong diff is how someone is talked into the wrong
# land, so `workspace status` and `diff` must refuse before they print anything.
outs=$(cd A && $M workspace status w --remote $U2 2>&1); rcs=$?
[ "$rcs" != "0" ] || fail "workspace status against another project exited 0"
case "$outs" in *refused*) ;; *) fail "workspace status printed a diff instead of refusing: $outs" ;; esac
case "$outs" in *D\ *|*removed*) fail "workspace status printed a diff of the other project's tree: $outs" ;; esac
echo "  5 workspace status refuses (exit $rcs) instead of printing a cross-project diff"

outd=$(cd A && $M diff w --remote $U2 2>&1); rcd=$?
[ "$rcd" != "0" ] || fail "diff against another project exited 0"
case "$outd" in *refused*) ;; *) fail "diff printed instead of refusing: $outd" ;; esac
echo "  6 diff refuses (exit $rcd), the path that does not go through remoteAgent"

# 7: RESOLVE with the wrong --remote is refused, like land.
outr=$(cd A && $M resolve F1 --workspace w --remote $U2 2>&1); rcr=$?
[ "$rcr" != "0" ] || fail "resolve against another project exited 0"
case "$outr" in *refused*) ;; *) fail "resolve was not refused: $outr" ;; esac
echo "  7 resolve refuses (exit $rcr)"

echo "REFUSAL TEXT (land):"
echo "$out" | sed 's/^/    /'

echo "cross-project land: ok"
