#!/bin/sh
# SPEED-show-path-flattens-main (b): `mochi show PATH` flattens main once per generation,
# and a landing moves it -- a file the landing adds is served by the next read.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B "$R/tools/remote/show_path_gen_memo_test.py" --mochi "$M" --mochid "$D"
