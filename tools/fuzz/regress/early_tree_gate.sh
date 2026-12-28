#!/bin/sh
# C31-R-tree-gate-early: a duplicate-path landing is refused before the planner runs,
# and an ordinary landing from the same base still lands.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
# C31-R-stale-base-tree: this fixture CONSTRUCTS a stale-base fork on purpose -- it is
# testing the join machinery, not the land default -- and a land now refreshes onto head
# first, which removes the fork before it can be joined. Opt this fixture out explicitly
# rather than weaken the default.
MOCHI_LAND_REFRESH=0; export MOCHI_LAND_REFRESH
exec python3 -B "$R/tools/remote/early_tree_gate_test.py" --mochi "$M" --mochid "$D"
