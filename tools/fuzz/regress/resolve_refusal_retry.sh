#!/bin/sh
# Outer refusal admission: retained 31-check witness plus compiled IO routes.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 "$R/tools/resolve_refusal_guard_test.py" "$@"
