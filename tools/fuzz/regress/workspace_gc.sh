#!/bin/sh
# C27-R-gc-status-read: `workspace gc` must resolve the programs it spawns on a host
# that is not FHS, and must honour the status deadline it was given.
#
# tools/workspace_gc_test.py existed but was in no gate, which is why two faults sat in
# it unnoticed: on this box `curl` was unreachable on the fixed PATH=/usr/bin:/bin the
# test sets, and `forgeGet` put the caller's --max-time BEFORE the default, so curl --
# which obeys the last occurrence -- used 2400 s and a stalled server held the client for
# forty minutes instead of the requested second. The test's own `served` section asserts
# the client gives up in under 7 s; it is the assertion that catches the second fault.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
(cd "$R/spec" && LEAN_NUM_THREADS=6 nice lake build mochi mochid) >/dev/null
exec python3 "$R/tools/workspace_gc_test.py"
