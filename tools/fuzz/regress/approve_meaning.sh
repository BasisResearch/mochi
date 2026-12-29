#!/bin/sh
# `approve-meaning NAME FINGERPRINT` approves ONE move of a definition and no other. Kiran
# 2026-12-30, "let's make my approval part of the code": a deliberate change of meaning has no
# equality to certify, so it is justified by a recorded decision -- in the tree, where every
# comparison reads it, not in a baseline pointer that only some comparisons cross. The
# fingerprint keeps it honest: a later, different change to the same constant stays red.
# Compiles three versions of a real Lean tree, because the fingerprint comes from a nodes file
# and a re-implementation here could pass while the shipped code was wrong.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$(CDPATH= cd -- "$(dirname -- "${1:-$R/spec/.lake/build/bin/mochi}")" && pwd)
if [ ! -x "$B/leanfacts" ]; then
  echo "setup: no leanfacts at $B/leanfacts; build it with: cd spec && lake build leanfacts"
  exit 2
fi
exec python3 -B -u "$R/tools/remote/approve_meaning_test.py" "$B/leanfacts"
