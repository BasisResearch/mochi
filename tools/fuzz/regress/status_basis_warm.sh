#!/bin/sh
# C31-R-status-basis-warm: the status basis for a new head is built off the request path,
# once per head, and after the conflicts items rather than beside them.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/status_basis_warm_test.py" --mochi "$M" --mochid "$D"
