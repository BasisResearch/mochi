#!/bin/sh
# C31-R-suite-per-head: mochi-suite-check end to end against a real daemon -- which heads
# it runs, what it publishes, what it reuses, and that a private project writes no public
# page. run_all.sh is stubbed inside the store so the case takes seconds; the suite itself
# has its own gates.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
(cd "$R/spec" && LEAN_NUM_THREADS=6 nice lake build mochi mochid) >/dev/null
exec sh "$R/tools/remote/suite_check_test.sh"
