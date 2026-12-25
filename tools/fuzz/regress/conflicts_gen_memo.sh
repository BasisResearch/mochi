#!/bin/sh
# C31-R-conflicts-gen: `mochi conflicts` answers from a per-generation memo, built
# once per publication, and a landing that makes a conflict shows it in the next reply.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/conflicts_gen_memo_test.py" --mochi "$M" --mochid "$D"
