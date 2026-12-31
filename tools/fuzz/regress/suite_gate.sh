#!/bin/sh
# Each root requires its own passing suite verdict.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 "$R/tools/site/mochid/suite_gate_test.py"
