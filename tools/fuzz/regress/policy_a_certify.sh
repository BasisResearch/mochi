#!/bin/sh
# POLICY-A: `leanfacts certify` accepts a proved equality to the stock definition -- plain,
# pointwise, either orientation -- and refuses a partial application, permuted arguments,
# a sorry, or a missing stock definition. Compiles a real Lean tree, because the statement
# is a HASH in tree-nodes output and the shape can only be matched on the Expr.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$(CDPATH= cd -- "$(dirname -- "${1:-$R/spec/.lake/build/bin/mochi}")" && pwd)
if [ ! -x "$B/leanfacts" ]; then
  echo "setup: no leanfacts at $B/leanfacts; build it with: cd spec && lake build leanfacts"
  exit 2
fi
exec python3 -B -u "$R/tools/remote/policy_a_certify_test.py" "$B/leanfacts"
