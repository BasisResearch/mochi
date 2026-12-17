#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
PYTHONDONTWRITEBYTECODE=1 python3 "$ROOT/tools/site/mochid/head_view_select_test.py" \
  "$ROOT/tools/site/mochid/head-view.py" "$1"
PYTHONDONTWRITEBYTECODE=1 python3 "$ROOT/tools/site/mochid/deploy_numbered_test.py"
