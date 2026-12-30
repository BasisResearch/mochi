#!/bin/sh
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 -B "$R/tools/remote/mode_plan_test.py" "$1" "$2"
