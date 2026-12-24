#!/bin/sh
# C31-R-regress-checkpoint: a killed suite run costs only the gate in flight. The join
# runs the whole suite on the joined tree and was killed at its 30 min TimeoutStartSec on
# 2026-12-24, throwing away 31 minutes of finished work; run_all.sh now records each
# finished gate against the CONTENT HASH of the tree it tested.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec sh "$R/tools/remote/regress_checkpoint_test.sh"
