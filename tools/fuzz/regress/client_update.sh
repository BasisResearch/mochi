#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/../../.." && pwd)
export MOCHI_TELEMETRY=0
sh "$root/tools/remote/auto_release_test.sh" "$1"
MOCHI="$1" sh "$root/tools/remote/upgrade_failure_test.sh"
SOURCE=0 sh "$root/tools/remote/upgrade_test.sh"
