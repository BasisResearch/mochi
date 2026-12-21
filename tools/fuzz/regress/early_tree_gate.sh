#!/bin/sh
# C31-R-tree-gate-early: a duplicate-path landing is refused before the planner runs,
# and an ordinary landing from the same base still lands.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/early_tree_gate_test.py" --mochi "$M" --mochid "$D"
