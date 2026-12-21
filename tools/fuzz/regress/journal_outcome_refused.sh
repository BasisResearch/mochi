#!/bin/sh
# C31-R-journal-outcome: a refused request must not log outcome=answered.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/journal_outcome_test.py" --mochi "$M" --mochid "$D"
