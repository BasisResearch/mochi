#!/bin/sh
# C31-R-fhs-fixtures: mosshi's run/attach paths, which were unrunnable on a host that is
# not FHS for two compounding reasons -- the daemon's fixed PATH=/usr/bin:/bin held no
# `script`, and mosshi-run called `script -q FILE CMD...` (BSD form), which util-linux
# parses as options and rejects. Neither fix alone makes this pass; the PTY case needs
# both. In no gate before, which is why it went unnoticed.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
(cd "$R/spec" && LEAN_NUM_THREADS=6 nice lake build cove-link) >/dev/null
exec sh "$R/tools/mosshi_run_test.sh"
