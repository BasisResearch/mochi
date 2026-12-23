#!/bin/sh
# The automatic merge must not repeat a fruitless attempt every minute (Kiran,
# 2026-12-21): the same heads with the same verdicts are skipped and backed off, a
# changed frontier runs at once, and the baseline is the last common change rather than
# an older green ancestor. Unit tests; no daemon and no Lean.
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 "$ROOT/tools/site/mochid/auto_merge_backoff_test.py"
