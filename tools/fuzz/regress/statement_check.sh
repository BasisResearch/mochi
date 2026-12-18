#!/bin/sh
# Preserve P5's five baseline cases and the independent actual-head regressions.
set -eu
D=$(CDPATH= cd -- "$(dirname -- "$0")/../../site/mochid" && pwd)
python3 "$D/statement_baseline_test.py"
python3 "$D/statement_check_test.py"
exec python3 "$D/statement_check_integration.py" "$(dirname -- "$1")"
