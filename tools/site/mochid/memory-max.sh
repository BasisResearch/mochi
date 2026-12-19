#!/bin/sh
# Bytes for mochid.service's MemoryMax: 40% of the box's RAM, with a 16 GiB floor
# that is itself bounded by the machine, and an explicit operator override.
#
# WHY THE FLOOR IS BOUNDED (C31-R-memory-max-floor, mem 2026-12-18). The floor used to
# be unconditional, so it only ever BOUND on a machine with less than 40 GiB of RAM --
# exactly the machines it is wrong for. On Kiran's 4-core 7 GB target box, which also
# runs a 5.4 GB llama-server, it asked for MemoryMax=16 GiB: more than the machine has,
# so the cgroup bounded nothing and the kernel OOM killer arrived first. Worse, mochid
# feeds this same number to `poolFor`, which then sized the planning pool from a 12.8 GiB
# planning budget that did not exist (poolFor 4 16G 4.8G = 2 children, each allowed the
# 8 GiB default, on a machine with 7 GB total). A limit above the machine's RAM is not a
# limit; it is a number that makes the sizing arithmetic wrong.
#
# WHAT THIS CANNOT KNOW, and so does not guess: on a box shared with other services --
# three mochid projects and a llama-server, in Kiran's case -- this service's SHARE is a
# policy decision, not a fact derivable from meminfo. Set MOCHID_MEMORY_MAX (bytes) to
# say what the share is; install.sh reports whichever number it used. The default below
# only promises never to exceed the machine.
#
# An optional meminfo path is for offline checks (tools/site/mochid/memory_test.sh).
set -eu
meminfo=${1:-/proc/meminfo}

# An explicit share always wins, and is reported as such.
if [ -n "${MOCHID_MEMORY_MAX:-}" ]; then
  case "$MOCHID_MEMORY_MAX" in
    *[!0-9]* | '') ;;   # not a plain byte count: fall through to the computed value
    *) echo "$MOCHID_MEMORY_MAX"; exit 0 ;;
  esac
fi

if [ ! -r "$meminfo" ]; then
  echo 17179869184
  exit 0
fi
awk '
  $1 == "MemTotal:" && $2 ~ /^[0-9]+$/ && $2 > 0 && $3 == "kB" {
    total = int($2 * 1024)
    want = int(total * 2 / 5)
    floor = 17179869184
    # The floor backstops the 40% rule on a big box; it may not push the limit above
    # the machine, because a MemoryMax over MemTotal can never be reached, so it bounds
    # nothing and misleads poolFor. On a machine too small to hold the floor, the 40%
    # rule stands alone -- which is the right shape for a shared box anyway, since it
    # leaves 60% for everything else running there.
    bytes = (floor <= total) ? (want > floor ? want : floor) : want
    printf "%.0f\n", bytes
    found = 1
    exit
  }
  END { if (!found) print "17179869184" }
' "$meminfo"
