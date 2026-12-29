#!/bin/sh
# A landing that is still planning must not hold every other write (C31-R-land-holds-writer).
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/land_plans_off_writer_test.py" --mochi "$M" --mochid "$D"
