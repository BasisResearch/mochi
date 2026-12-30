#!/bin/sh
# Check the recorder wire format, window analysis and client error classes.
set -eu
D=$(CDPATH= cd -- "$(dirname -- "$0")/../../health/telemetry" && pwd)
python3 -B "$D/test_telemetry.py"
sh "$D/test_client.sh"
echo "client_telemetry: pass"
