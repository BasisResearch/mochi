#!/bin/sh
# Keep mapped refresh's observational reader equal to the canonical planner.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
MOCHI_REFRESH_TEST_MOCHI=${1:-$R/spec/.lake/build/bin/mochi}
MOCHI_REFRESH_TEST_MOCHID=${2:-$R/spec/.lake/build/bin/mochid}
export MOCHI_REFRESH_TEST_MOCHI MOCHI_REFRESH_TEST_MOCHID
exec sh "$R/tools/refresh_snapshots_test.sh"
