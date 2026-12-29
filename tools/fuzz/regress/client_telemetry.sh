#!/bin/sh
# The client's telemetry: what it sends, what the recorder accepts and keeps, and when the
# per-build check speaks. From 2026-12-25 to 2026-12-29 the installed recorder refused every
# failure report, and nothing in the suite ran these tests.
set -eu
D=$(CDPATH= cd -- "$(dirname -- "$0")/../../health/telemetry" && pwd)
python3 -B "$D/test_telemetry.py"
sh "$D/test_client.sh"
echo "client_telemetry: pass"
