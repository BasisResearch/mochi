#!/bin/sh
# Finish a claude-harness run (as root, after its agents are stopped), the same for E1 and E2
# (PREREG amendment 2026-12-10, E2-iso): mark it finished; move its transcripts and scratch files to the
# root-only archive; give the grader the sealed W2/W3 oracles; grade as the agents' user; meter; lock the
# run so no later run's agents can read it.
#   finish_run.sh RUN_DIR STATUS_FILE   (E1: /root/e1-status.json, E2: /root/e2-status.json)
set -u
R=$1; STATUS=$2; X=$(dirname "$(realpath "$0")")
PROFILE=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1])).get('profile') or 'second')" $R/run.json)
OWNER=$(stat -c %U $R)
python3 $X/claude_driver.py finish $R >/dev/null
chown $OWNER $R/run.json     # some claude_driver versions rewrite it as root; the grader records its status there
python3 $X/archive_transcripts.py $R > $R/archive.out 2>&1
[ -f $R/sealed/oracles.json ] && install -o $OWNER -m 644 $R/sealed/oracles.json $R/oracles.json
PY=python3; grep -q '"workload": "W[23]"' $R/run.json && PY=/opt/e1-env/django/bin/python   # Django's test env
su $OWNER -c "cd $X && $PY grade_run.py $R" > $R/grade.out 2>&1; echo "grade rc=$?" >> $R/grade.out
P=""; grep -q -- '"--profile"' $X/meter.py && P="--profile $PROFILE"   # older copies count one profile only
python3 $X/meter.py $R --status $STATUS $P > $R/meter.out 2>&1
echo FINISHED > $R/finish.done
chown root:root $R && chmod 700 $R
