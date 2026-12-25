#!/bin/sh
# SPEED/fast-lane: a cheap request gets a reserved planning slot, so it never queues
# behind a 400-580 s land. In production's hour to 2026-12-24, agent:workspace-rm waited
# 1,224 s and 861 s for plans of 0.43 s and 0.48 s. Asserts the daemon's recorded
# decision (pool=cheap|agent|auto), not a clock: nothing on a test store is expensive
# enough to hold a slot, so a timing differential cannot show this.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
(cd "$R/spec" && LEAN_NUM_THREADS=6 nice lake build mochi mochid) >/dev/null
exec sh "$R/tools/remote/cheap_lane_test.sh"
