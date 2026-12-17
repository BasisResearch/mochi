#!/bin/sh
# Approved per-attempt resolve reply: real commit and lost-ack replay.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 "$R/tools/resolve_reply_effect_test.py" "$@"
