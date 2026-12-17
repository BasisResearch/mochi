#!/bin/sh
# C31-R-checkout-job-caps: a basis read must not kill the serving parent.
set -eu
M=$1 D=$2
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 -B "$R/tools/remote/read_cap_test.py" --mochi "$M" --mochid "$D"
