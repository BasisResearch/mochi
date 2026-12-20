#!/bin/sh
# K-green-head: the green revision is published for clients, and a head the checker
# cannot CONFIRM is not treated as a red head.
#
# `mochi-statement-check` calls `main_head()` a third time only to confirm main has
# not moved since the check began. On a loaded box that `mochi log` fails, and the
# raise turned a green head into a failed service run: the published history showed
#   at=1954 ok=True  exit=0
#   at=1954 ok=False exit=5  error: "mochi log failed (exit 1)"
# and the journal showed the green line followed by a bare `status=1/FAILURE` with
# no reason, because the loop's inner `except` published but never printed. Green
# stayed pinned at 1867 while main ran on to 1954.
#
# The three cases each fail on the pre-fix checker (checked by hand against main's
# copy): no published green.json; an unconfirmable head exits 1 with EMPTY output;
# a failing head is not named.
# Usage: tools/fuzz/regress/statement_green.sh [MOCHI] [MOCHID]   (python3 only)
set -u
R=$(cd "$(dirname "$0")/../../.." && pwd)
T=$R/tools/site/mochid/statement_green_test.py
command -v python3 >/dev/null 2>&1 || { echo "setup: python3 is not on PATH"; exit 2; }
[ -f "$T" ] || { echo "setup: no $T"; exit 2; }
out=$(python3 "$T" 2>&1); rc=$?
if [ "$rc" != 0 ]; then
  echo "FAIL: the green-head cases did not pass (exit $rc)"
  printf '%s\n' "$out" | tail -12
  exit 1
fi
printf '%s\n' "$out" | tail -1
exit 0
