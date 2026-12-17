#!/bin/sh
set -eu
M=$1 D=$2
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 -B "$R/tools/remote/boot_flags_test.py" --mochi "$M" --mochid "$D"
