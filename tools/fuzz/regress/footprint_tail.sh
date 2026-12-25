#!/bin/sh
# C31-R-foot-tail: the footprint tables must not go stale behind landings.
# Named footprint_tail rather than foot_tail because 2105/2106 already added
# the latter path on the other forked line, and the same new path on both
# lines collides as a directory-tree conflict.
# Production carried a 267-change delta for a week across 17 boots, and every
# forked plan folded it again at about 1.15 s a change (246.5 s against 18.1 s
# with fresh tables, 5.8 s to write them).
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B -u "$R/tools/remote/footprint_tail_test.py" --mochi "$M" --mochid "$D"
