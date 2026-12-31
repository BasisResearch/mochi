#!/bin/sh
# Run the same pending-read and same-path cases as the mandatory regression suite.
set -eu
dir=$(cd "$(dirname "$0")/fuzz/regress" && pwd)
sh "$dir/refresh_refusal_lands.sh" "$@"
sh "$dir/refresh_open_writes.sh" "$@"
