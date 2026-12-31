#!/bin/sh
# A store with no spec/pinned lands without a statement check; adding the file turns it on.
set -eu
R=$(cd "$(dirname "$0")/../../.." && pwd)
exec python3 -B "$R/tools/remote/no_policy_test.py" --mochi "$1" --mochid "$2"
