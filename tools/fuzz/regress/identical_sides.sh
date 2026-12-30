#!/bin/sh
# A merge of heads leaves no conflict on a file whose sides are the same bytes.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/identical_sides_test.py" --mochi "$M" --mochid "$D"
