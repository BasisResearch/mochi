#!/bin/sh
# Byte/mode edits, incoming modes, structural recovery, repeats and refusal on
# all three client routes. The daemon runs only on a private temporary store.
set -eu
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
exec python3 "$(dirname "$0")/../refresh_modes.py" --bin "$B"
