#!/bin/sh
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
(cd "$R/spec" && LEAN_NUM_THREADS=6 nice lake build leanfacts) >/dev/null
# C31-R-stale-base-tree: this fixture CONSTRUCTS a stale-base fork on purpose -- it is
# testing the join machinery, not the land default -- and a land now refreshes onto head
# first, which removes the fork before it can be joined. Opt this fixture out explicitly
# rather than weaken the default.
MOCHI_LAND_REFRESH=0; export MOCHI_LAND_REFRESH
exec python3 "$R/tools/site/mochid/auto_checked_merge_test.py"
