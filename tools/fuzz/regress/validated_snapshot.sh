#!/bin/sh
# Validated snapshot selection refuses stale, partial and untrusted evidence, and never publishes.
set -eu
M=${1:?usage: validated_snapshot.sh MOCHI [MOCHID]}
exec python3 -B "$(dirname "$0")/../../validated_snapshot_test.py" --mochi "$M"
