#!/bin/bash
# E2-iso restore: puts back everything apply.sh changed, from this directory's backups.
set -uo pipefail
B=$(dirname "$(realpath "$0")")
cp -a $B/mochi-evals/. /etc/mochi-evals/
systemctl disable --now e2iso-egress.service 2>/dev/null; nft delete table inet e2iso_egress 2>/dev/null
rm -f /etc/systemd/system/e2iso-egress.service /etc/mochi/e2iso-egress.nft; systemctl daemon-reload
while read -r t; do [ -e "$t" ] && setfacl -x u:evals "$t" 2>/dev/null; done < $B/targets.txt
setfacl --restore=$B/acl.before 2>/dev/null || true
while read -r own mode d; do chown "$own" "$d"; chmod "$mode" "$d"; done < $B/rundirs.before
cp -a $B/finish.sh /srv/e2/finish.sh
cp -a $B/prepare_run.e2.py /srv/e2/harness/tools/experiment/prepare_run.py
cp -a $B/prepare_run.e1.py /srv/e1/tools/experiment/prepare_run.py

cp -a $B/grade_run.e2.py /srv/e2/harness/tools/experiment/grade_run.py
echo "restored from $B"
# E2-iso-transcripts (2026-12-10 13:5x): meter/grade/prepare on both copies, finish.sh; transcripts back from the archive
cp -a $B/meter.e2.py /srv/e2/harness/tools/experiment/meter.py; cp -a $B/meter.e1.py /srv/e1/tools/experiment/meter.py
cp -a $B/grade_run.e1.py /srv/e1/tools/experiment/grade_run.py; cp -a $B/finish.sh.2 /srv/e2/finish.sh
( cd /root/eval-transcripts && find . -mindepth 1 -type d -name "*e1runs-*" -prune | while read d; do mkdir -p "/$(dirname "$d")"; mv "$d" "/$d"; done )
