#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
PYTHONDONTWRITEBYTECODE=1 python3 "$ROOT/tools/mogi_incremental_test.py" "$1"
