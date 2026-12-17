#!/bin/sh
# Full response equality, loaded/mapped modes, nonempty concurrent files and modes.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT HUP INT TERM
python3 "$R/tools/diag/c27-view-merged/run.py" --out "$T"
