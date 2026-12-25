#!/bin/sh
# Every heavy background unit on the box yields CPU and IO to agents and is memory-bounded.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 -B "$R/tools/site/mochid/unit_priority_test.py"
