#!/bin/sh
# C31-R-refusal-hint: a 503 that carried a reason is an ANSWER -- say the request was
# refused and not applied, show the reason, and keep the "may have been applied" advice
# for a real no-answer (502/504, a timeout, or no body). A proxy's HTML 503 stays
# cautious: nginx answers that for an upstream that may still be applying the request.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
(cd "$R/spec" && LEAN_NUM_THREADS=6 nice lake build mochi) >/dev/null
exec sh "$R/tools/remote/refusal_hint_test.sh"
