#!/bin/sh
# C31-R-obligations-gen: `mochi obligations` answers from a per-generation memo, each reply
# mode separately, and a landing that adds a sorry shows it in the next reply.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/obligations_gen_memo_test.py" --mochi "$M" --mochid "$D"
