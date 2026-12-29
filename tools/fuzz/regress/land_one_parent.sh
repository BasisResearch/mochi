#!/bin/sh
# A landing never publishes a change with several parents (2233: its file modes did).
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/land_one_parent_test.py" --mochi "$M" --mochid "$D"
