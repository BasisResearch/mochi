#!/bin/sh
# Preserve P5's five baseline cases and the independent actual-head regressions.
set -eu
D=$(CDPATH= cd -- "$(dirname -- "$0")/../../site/mochid" && pwd)
# These drive the real box checker, which spawns leanfacts. `lake build mochi mochid`
# does not build it, so on a pristine checkout 12 of the 13 cases failed with a
# missing-file error from inside Python. run_all.sh builds it now; say so clearly if
# something else runs this without it.
B=$(CDPATH= cd -- "$(dirname -- "$1")" && pwd 2>/dev/null) || B=
if [ -n "$B" ] && [ ! -x "$B/leanfacts" ]; then
  echo "setup: no leanfacts at $B/leanfacts -- these cases run the real checker, which spawns it;"
  echo "setup: build it with: cd spec && lake build leanfacts"
  exit 2
fi
python3 "$D/statement_baseline_test.py"
python3 "$D/statement_check_test.py"
python3 "$D/statement_multihead_test.py"
python3 "$D/policy_a_test.py"
exec python3 "$D/statement_check_integration.py" "$(dirname -- "$1")"
