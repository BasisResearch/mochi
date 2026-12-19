#!/bin/sh
# Check the generated unit against small/large boxes, the explicit override, and
# unavailable meminfo. C31-R-memory-max-floor: the 16 GiB floor may not push MemoryMax
# above the machine's own RAM, because a limit over MemTotal bounds nothing and is also
# what mochid feeds to poolFor.
set -eu
D=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
write_meminfo() {
  printf 'MemTotal:       %s kB\nMemAvailable: 1 kB\n' "$1" > "$T/meminfo"
}
check() {
  label=$1; kb=$2; expected=$3
  write_meminfo "$kb"
  actual=$(sh "$D/memory-max.sh" "$T/meminfo")
  [ "$actual" = "$expected" ] || { echo "FAIL $label: $actual != $expected"; exit 1; }
  if [ -f "$D/mochid.service" ]; then
    sed "s/^MemoryMax=.*/MemoryMax=$actual/" "$D/mochid.service" > "$T/mochid.service"
    [ "$(sed -n 's/^MemoryMax=//p' "$T/mochid.service")" = "$expected" ]
  fi
  echo "PASS $label: MemoryMax=$actual"
}
# Boxes too small to hold the 16 GiB floor: the 40% rule stands alone, so the limit
# stays inside the machine. Kiran's target box is the 7 GiB row.
check 4GiB 4194304 1717986918
check 7GiB-target-box 7340032 3006477107
check 8GiB 8388608 3435973836
# The floor fits from 16 GiB up, and 40% overtakes it at 40 GiB.
check 16GiB 16777216 17179869184
check 40GiB 41943040 17179869184
check 128GiB 134217728 54975581388
check box123GiB 128974848 52828097740

# THE INVARIANT, checked across the range rather than at the rows above: the limit is
# never more than the machine has. This is the thing the unconditional floor broke.
kb=1048576
while [ "$kb" -le 268435456 ]; do
  write_meminfo "$kb"
  got=$(sh "$D/memory-max.sh" "$T/meminfo")
  total=$((kb * 1024))
  [ "$got" -le "$total" ] || { echo "FAIL invariant: MemTotal ${kb}kB -> $got > $total"; exit 1; }
  kb=$((kb * 2))
done
echo 'PASS invariant: MemoryMax never exceeds MemTotal (1 GiB .. 256 GiB)'

# An operator's explicit share wins, and a malformed one falls back to the computation.
write_meminfo 7340032
[ "$(MOCHID_MEMORY_MAX=2684354560 sh "$D/memory-max.sh" "$T/meminfo")" = 2684354560 ] \
  || { echo 'FAIL override: MOCHID_MEMORY_MAX ignored'; exit 1; }
[ "$(MOCHID_MEMORY_MAX=2G sh "$D/memory-max.sh" "$T/meminfo")" = 3006477107 ] \
  || { echo 'FAIL override: a non-byte-count override should fall back, not be passed through'; exit 1; }
[ "$(MOCHID_MEMORY_MAX= sh "$D/memory-max.sh" "$T/meminfo")" = 3006477107 ] \
  || { echo 'FAIL override: an empty override should fall back'; exit 1; }
echo 'PASS override: an explicit byte count wins; a malformed one falls back'

[ "$(sh "$D/memory-max.sh" "$T/missing")" = 17179869184 ]
printf 'MemAvailable: 123456789 kB\n' > "$T/meminfo"
[ "$(sh "$D/memory-max.sh" "$T/meminfo")" = 17179869184 ]
printf 'MemTotal: invalid kB\n' > "$T/meminfo"
[ "$(sh "$D/memory-max.sh" "$T/meminfo")" = 17179869184 ]
echo 'PASS unavailable/malformed MemTotal: 16 GiB fallback'
