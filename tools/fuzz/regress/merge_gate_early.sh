#!/bin/sh
# C31-R-merge-gate-early: a request refused for want of a clean joined-tree statement
# check is refused before it is planned, and a single-head refresh is still served.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/merge_gate_early_test.py" --mochi "$M" --mochid "$D"
