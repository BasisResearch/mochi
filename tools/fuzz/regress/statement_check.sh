#!/bin/sh
# Preserve P5's five baseline cases and the independent actual-head regressions.
set -eu
D=$(CDPATH= cd -- "$(dirname -- "$0")/../../site/mochid" && pwd)
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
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
# Every script runs, even after one fails: `set -e` plus a plain chain stopped at the
# first failure, so a later fault could not be seen at all -- on the box that made
# "1 failed" read as "the rest passed" when the rest had never run. Each script already
# collects its own cases; this collects the scripts.
failed=""
for t in statement_baseline_test.py statement_check_test.py statement_multihead_test.py          policy_a_test.py policy_a_cause_test.py; do
  if ! python3 "$D/$t"; then failed="$failed $t"; fi
done
if ! python3 "$R/tools/site/mochid/statement_check_integration.py" "$(dirname -- "$1")"; then
  failed="$failed statement_check_integration.py"
fi
if [ -n "$failed" ]; then
  echo "statement_check: FAILED in:$failed"
  exit 1
fi
echo "statement_check: every script passed"
