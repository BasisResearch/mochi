#!/bin/sh
# C31-R-wsnew-span: every phase of an agent:workspace-new request must have a
# name on its journal line. Production left about 1.8 s of a 4.8 s request (p95
# 8.2 s) uncovered by any phase, which is where the SPEED work had to start.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B -u "$R/tools/remote/wsnew_phase_test.py" --mochi "$M" --mochid "$D"
