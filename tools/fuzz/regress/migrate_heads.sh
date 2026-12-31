#!/bin/sh
# A store with several heads migrates to the one head that holds every edit, or not at all.
set -eu
R=$(cd "$(dirname "$0")/../../.." && pwd)
exec python3 -B "$R/tools/remote/migrate_heads_test.py" --mochi "$1" --mochid "$2"
