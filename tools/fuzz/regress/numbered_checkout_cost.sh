#!/bin/sh
# `workspace new --base N` behind main must cost about what `--base head` does.
set -eu
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
exec python3 "$(dirname "$0")/../numbered_checkout.py" "$B"
