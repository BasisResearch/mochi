#!/bin/sh
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
(cd "$R/spec" && LEAN_NUM_THREADS=6 nice lake build leanfacts) >/dev/null
exec python3 "$R/tools/site/mochid/auto_checked_merge_test.py"
