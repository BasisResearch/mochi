#!/bin/sh
# A migrated store lands a statement change approved in the same landing, and no other.
set -eu
R=$(cd "$(dirname "$0")/../../.." && pwd)
exec python3 -B "$R/tools/remote/approved_change_test.py" --mochi "$1" --mochid "$2"
