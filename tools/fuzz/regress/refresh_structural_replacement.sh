#!/bin/sh
# Whole refresh, both file/directory transitions, local and private daemon.
set -eu
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
exec python3 "$(dirname "$0")/../structural.py" --bin "$B"
