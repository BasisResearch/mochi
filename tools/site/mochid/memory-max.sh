#!/bin/sh
# Bytes for mochid.service: 40% of the box's RAM, with the existing 16 GiB floor.
# install.sh runs this on the box. An optional meminfo path is for offline checks.
set -eu
meminfo=${1:-/proc/meminfo}
if [ ! -r "$meminfo" ]; then
  echo 17179869184
  exit 0
fi
awk '
  $1 == "MemTotal:" && $2 ~ /^[0-9]+$/ && $2 > 0 && $3 == "kB" {
    bytes = int($2 * 1024 * 2 / 5)
    if (bytes < 17179869184) bytes = 17179869184
    printf "%.0f\n", bytes
    found = 1
    exit
  }
  END { if (!found) print "17179869184" }
' "$meminfo"
