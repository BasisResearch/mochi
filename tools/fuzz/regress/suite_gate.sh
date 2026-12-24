#!/bin/sh
# C31-R-suite-per-head: the full regression suite runs on every new numbered head, not
# only inside the auto-merge's join, and a deploy refuses a revision without a passing
# suite verdict. A single head skips the join ("no join needed"), which is how 2050
# reached production with only the statement check behind it.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 "$R/tools/site/mochid/suite_gate_test.py"
