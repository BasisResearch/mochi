#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
(cd "$ROOT/spec" && LEAN_NUM_THREADS=6 nice lake build mogi)
PYTHONDONTWRITEBYTECODE=1 python3 "$ROOT/tools/site/mochid/mirror_hold_test.py"
sh "$ROOT/tools/remote/mirror_guard_test.sh"
