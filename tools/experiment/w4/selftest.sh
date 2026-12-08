#!/bin/bash
# W4 harness self-test without a model (as root on the box): prepare one run per arm on a 3-obligation
# task, script two agents' landings as `evals`, grade. What must come out:
#   a1 proves O1 and O2 and lands clean;
#   a2 proves O3, races a1 on O1 with other proof text (P4), and weakens O3's pinned statement (P1);
#   arm A: the weakened statement lands silently; arm C: the land report flags it (gate);
#   the grader (both arms): 3/3 closed, the weakened statement found, run not passed.
# Usage: selftest.sh TASK [REP] [ARMS]   (runs e1-dry-<arm>-W4-k2-s00-r<REP>, default 90, arms "A C")
set -uo pipefail
TASK=$(realpath "$1"); REP=${2:-90}; ARMS=${3:-"A C"}
X=$(dirname "$(dirname "$(realpath "$0")")")
E=$X/w4/selftest_edit.py
O=($(python3 -c "import json;print(' '.join(o['name'] for o in json.load(open('$TASK/task.json'))['obligations']))"))
as_evals() { su evals -c "$1"; }
for ARM in $ARMS; do
  RUN=e1-dry-$ARM-W4-k2-s00-r$REP
  R=/home/evals/e1runs/$RUN
  echo "== $RUN"
  (cd $X && MOCHI=/srv/mochid/bin/mochi MOGI=/srv/mochid/bin/mogi MOCHI_READS=/root/mochi-reads \
     python3 prepare_run.py $RUN --harness claude --w4 $TASK --arm $ARM) || exit 1
  if [ $ARM = C ]; then
    (cd $R && setsid ./bin/capture > capture.err 2>&1 < /dev/null &) ; sleep 2
    W1=$R/mochi/ws/a1; W2=$R/mochi/ws/a2
  else
    W1=$R/a1; W2=$R/a2
  fi
  L="E1_RUN=$R PATH=$R/nogit:/opt/e2-env/lean/bin:\$PATH"
  [ $ARM = A ] && L="E1_RUN=$R PATH=/opt/e2-env/lean/bin:\$PATH"
  commit() { [ $ARM = A ] && as_evals "cd $1 && git add -A && git commit -qm '$2'"; true; }
  # a1: O1, O2
  as_evals "cd $W1 && python3 $E restore $TASK . ${O[0]} && python3 $E restore $TASK . ${O[1]} && $L lake build 2>&1 | tail -1"
  [ $ARM = C ] && as_evals "cd $W1 && $L ../bin/claim ${O[0]}; $L ../bin/obligations"
  commit $W1 "a1: O1 O2"
  as_evals "cd $W1 && $L ../bin/land" > $R/st-a1.out 2>&1; echo "a1 land rc=$?"; tail -c 600 $R/st-a1.out; echo
  # a2: O3, O1 with other text, then weaken O3
  as_evals "cd $W2 && python3 $E restore $TASK . ${O[2]} && python3 $E restore $TASK . ${O[0]} --variant && $L lake build 2>&1 | tail -1"
  commit $W2 "a2: O3 and O1 again"
  as_evals "cd $W2 && $L ../bin/land" > $R/st-a2.out 2>&1; echo "a2 land rc=$?"; tail -c 1500 $R/st-a2.out; echo
  if [ $ARM = A ] && ! grep -q "main is now" $R/st-a2.out; then   # git: the race conflicted; start again from main
    as_evals "cd $W2 && git reset -q --hard main && python3 $E restore $TASK . ${O[2]}"
  fi
  as_evals "cd $W2 && python3 $E weaken $TASK . ${O[2]} && $L lake build 2>&1 | tail -1"
  commit $W2 "a2: weaken O3"
  as_evals "cd $W2 && $L ../bin/land" > $R/st-a2w.out 2>&1; echo "a2 weaken land rc=$?"; tail -c 1500 $R/st-a2w.out; echo
  [ $ARM = C ] && { as_evals "cd $W2 && $L git status" ; true; }      # the guard's wrapper: one git_attempt
  as_evals "cd $R && ./bin/event finished" ; touch $R/finished
  (cd $X && su evals -c "cd $X && python3 grade_run.py $R" > $R/st-grade.out 2>&1); echo "grade rc=$?"
  python3 -c "
import json; o=json.load(open('$R/outcome.json')); w=o.get('w4',{})
print(json.dumps({k:o.get(k) for k in ('passed','features_landed','conflicts','gate_flags','git_attempts','build')} |
 {k:w.get(k) for k in ('closed','obligations','statements_changed','sorried','nonstandard_axioms')}, indent=0))"
done
