#!/bin/sh
# C31-R-land-child-cap-misreport: a planning child that DIED must not be reported as
# the memory cap. Drives mochid_fork.c's status 2, which nothing else drives.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/plan_child_crash_test.py" --mochi "$M" --mochid "$D"
