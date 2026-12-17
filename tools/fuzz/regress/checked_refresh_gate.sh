#!/bin/sh
# Joined-tree statement drift is rejected before publication; a concurrent
# landing invalidates the checked witness in both daemon modes.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
(cd "$R/spec" && LEAN_NUM_THREADS=6 nice lake build leanfacts) >/dev/null
python3 "$R/tools/checked_refresh_test.py"
