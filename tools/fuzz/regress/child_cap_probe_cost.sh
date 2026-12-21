#!/bin/sh
# C31-R-speed-probe-cost: the child memory cap must be enforced without walking the
# child's page tables. mochid_fork.c sampled /proc/PID/smaps_rollup every 100 ms, which
# perf put at 6.1% of production's daemon CPU (18 ms a probe at 3.6 GB resident).
# Checks the cap still fires, the statm screen is worth having, and that a child far
# below the cap costs no smaps_rollup reads at all.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B -u "$R/tools/remote/child_cap_probe_test.py" --mochi "$M" --mochid "$D"
