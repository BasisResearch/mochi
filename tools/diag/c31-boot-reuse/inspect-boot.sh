#!/bin/sh
# Read-only box audit. Run ON the box via fleet-run; no store/daemon mutations.
# Usage: fleet-run sh inspect-boot.sh '2026-12-14 00:00:00' ['2026-12-14 23:59:59']
set -eu
since=${1:?give the boot window start}; until=${2:-now}
store=$(systemctl show mochid -p WorkingDirectory --value)
[ -n "$store" ] || { echo 'mochid WorkingDirectory is unset' >&2; exit 1; }
systemctl show mochid -p MainPID -p ActiveEnterTimestamp -p WorkingDirectory
journalctl -u mochid --since "$since" --until "$until" --no-pager -o short-iso-precise
for f in boot-index-v1 boot-index-stamp-v1 text-index boot-text-stamp-v1; do
  stat -c '%n size=%s modified=%y changed=%z' "$store/.mochi/footprint/$f" || true
done
# This is current load, NOT the historical boot load. Retain the distinction.
printf 'audit-time load (not boot-time): '
cat /proc/loadavg
