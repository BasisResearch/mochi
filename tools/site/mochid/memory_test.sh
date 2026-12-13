#!/bin/sh
# Check the generated unit against small/large boxes and unavailable meminfo.
set -eu
D=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
check() {
  label=$1; kb=$2; expected=$3
  printf 'MemTotal:       %s kB\nMemAvailable: 1 kB\n' "$kb" > "$T/meminfo"
  actual=$(sh "$D/memory-max.sh" "$T/meminfo")
  [ "$actual" = "$expected" ] || { echo "FAIL $label: $actual != $expected"; exit 1; }
  if [ -f "$D/mochid.service" ]; then
    sed "s/^MemoryMax=.*/MemoryMax=$actual/" "$D/mochid.service" > "$T/mochid.service"
    [ "$(sed -n 's/^MemoryMax=//p' "$T/mochid.service")" = "$expected" ]
  fi
  echo "PASS $label: MemoryMax=$actual"
}
check 8GiB 8388608 17179869184
check 40GiB 41943040 17179869184
check 128GiB 134217728 54975581388
check box123GiB 128974848 52828097740
[ "$(sh "$D/memory-max.sh" "$T/missing")" = 17179869184 ]
printf 'MemAvailable: 123456789 kB\n' > "$T/meminfo"
[ "$(sh "$D/memory-max.sh" "$T/meminfo")" = 17179869184 ]
printf 'MemTotal: invalid kB\n' > "$T/meminfo"
[ "$(sh "$D/memory-max.sh" "$T/meminfo")" = 17179869184 ]
echo 'PASS unavailable/malformed MemTotal: 16 GiB fallback'
