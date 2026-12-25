#!/bin/sh
# C31-R-child-flush: a planning child must flush its own stdio before _exit, or anything
# printed inside it is discarded. stdout is block-buffered whenever the daemon's output is
# redirected to a file, which is how it runs under systemd, so child-side phase logging
# produced NOTHING on Linux (MEM's child_plan_phases.sh, 2097/2098): the lines were written
# and thrown away, not never written. Compiles the real trusted shim against a harness
# whose child prints and returns; reproduces with the flush removed.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 "$R/tools/diag/c31-child-flush/check.py"
