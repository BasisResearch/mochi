#!/bin/bash
# Finish an opencode run (as root; PREREG amendment 2026-12-18): stop its agents, grade it, count its
# tokens, move what they left in shared temporary folders to the root-only archive, and lock the run so no
# later run's agents can read it.   finish_oc.sh RUN_DIR
set -u
R=$(realpath "$1"); X=$(dirname "$(realpath "$0")"); U=e1oc; RUN=$(basename "$R")
[ "$(id -u)" = 0 ] && [ "$(dirname "$R")" = /home/$U/e1runs ] && [ -f "$R/run.json" ] || { echo "usage: finish_oc.sh /home/$U/e1runs/RUN (as root)" >&2; exit 2; }
[ ! -e "$R/finish.done" ] || { echo "$RUN is finished already" >&2; exit 2; }
cd /
as() { setpriv --reuid $U --regid $U --init-groups --no-new-privs --inh-caps=-all --bounding-set=-all \
         env -i PATH=/opt/$U/bin:/usr/bin:/bin HOME=/home/$U GIT_CONFIG_GLOBAL=/opt/$U/etc/gitconfig LANG=C.UTF-8 TZ=UTC "$@"; }
# 1. every process of the agents' user is this run's (one run at a time); after this nothing races us
pkill -TERM -u $U; for _ in 1 2 3 4 5; do pgrep -u $U >/dev/null || break; sleep 1; done; pkill -KILL -u $U; sleep 0.5
pgrep -u $U >/dev/null && { echo "$U still has processes; not finishing" >&2; exit 1; }
# 2. root writes below only through plain files: an agent may have left a link or a pipe in their place
bad=$(find "$R" -maxdepth 1 ! -type f ! -type d ! -path "$R" -print)
[ -z "$bad" ] || { echo "not plain files in the run: $bad; look at them before finishing" >&2; exit 1; }
as touch "$R/finished"                                   # stops arm C's capture and arm B's queue
for _ in $(seq 10); do pgrep -f "$R/mochi\$" >/dev/null || break; sleep 1; done
as env E1_RUN="$R" python3 /opt/$U/harness/runtools.py event finished
# 3. grade: W1 by root, as its tests run in Docker; W2/W3 tests run the agents' code here, so as their user
if grep -q '"workload": "W[23]"' "$R/run.json"; then
  [ -f "$R/sealed/oracles.json" ] && install -o $U -g $U -m 600 "$R/sealed/oracles.json" "$R/oracles.json"
  as /opt/e1-env/django/bin/python /opt/$U/harness/grade_run.py "$R" > /tmp/$RUN.grade 2>&1
elif grep -q '"workload": "W0"' "$R/run.json"; then
  as python3 /opt/$U/harness/grade_run.py "$R" > /tmp/$RUN.grade 2>&1
else
  /opt/e1grade/bin/python "$X/grade_run.py" "$R" > /tmp/$RUN.grade 2>&1
fi
rc=$?; pkill -KILL -u $U
# 4. lock, then keep the rest beside the run
chown root:root "$R"; chmod 700 "$R"
mv /tmp/$RUN.grade "$R/grade.out"; echo "grade rc=$rc" >> "$R/grade.out"
python3 "$X/oc_tokens.py" "$R" > "$R/tokens.out" 2>&1; trc=$?
A=/root/eval-transcripts/scratch/$RUN; mkdir -p "$A"; chmod 700 /root/eval-transcripts
find /tmp /var/tmp /dev/shm -xdev -mindepth 1 -maxdepth 1 -user $U -exec mv -t "$A" -- {} + 2>/dev/null
echo FINISHED > "$R/finish.done"
echo "$RUN grade rc=$rc tokens rc=$trc"; tail -n 1 "$R/tokens.out"
[ $rc = 0 ] && [ $trc = 0 ]
