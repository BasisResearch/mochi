#!/bin/sh
# Compare complete cold local commands with the prior planner in the same build.
set -eu
R=$(CDPATH= cd -- "$(dirname "$0")/../../.." && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' 0
exec_code=0
python3 "$R/tools/diag/c27-local-refresh-resolve/check.py" "$1" "$T/results" || exec_code=$?
exit "$exec_code"
