#!/bin/sh
# C31-G7-head-view: MOCHI MOCHID SEED OUT, private same-daemon A/B.
set -eu
exec python3 "$(dirname "$0")/head_view_ab.py" "$@"
