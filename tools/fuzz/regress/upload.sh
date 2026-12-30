#!/bin/sh
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 -B "$R/tools/remote/upload_test.py" "$1" "$2"
