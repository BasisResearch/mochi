#!/bin/sh
# C27-R-wsnew-adopts-id: an existing store-side workspace ID is reserved.
set -eu
R=$(CDPATH= cd -- "$(dirname "$0")/../../.." && pwd)
exec python3 "$R/tools/remote/wsnew_holder_test.py" "$1" "$2"
