#!/bin/sh
set -eu
D=$(CDPATH= cd -- "$(dirname -- "$0")/../../site/mochid" && pwd)
exec python3 -B "$D/statement_green_test.py"
