#!/bin/bash
# Prepare and drive opencode runs one after another, on the box as root; stops at the first one whose harness
# failed (an agent's failure is a result, and goes on).   oc_series.sh RUN...
cd "$(dirname "$(realpath "$0")")" || exit 2
for run in "$@"; do
  echo "$(date '+%F %T') $run: start"
  r=$(python3 -B prepare_run.py "$run") && python3 -B oc_drive.py "$r" || { echo "$(date '+%F %T') $run: HARNESS FAILED, series stopped"; exit 1; }
  echo "$(date '+%F %T') $run: graded"
done
