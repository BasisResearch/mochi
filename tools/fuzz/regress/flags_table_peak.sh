#!/bin/sh
# C31-R-flags-peak: `mochid flags-table` must report the rebuild's PEAK memory, not the
# resident set left over at the end.
#
# WHAT WENT WRONG. The line read `rss_mb=` from `residentBytes` AFTER the rebuild had freed its
# working set. On a clone of production's store (2,110 landings) it said rss_mb=1064 for a run
# whose externally sampled peak was 8,055 MB: an eightfold understatement. That is the same
# wrong-moment error as `endJob`'s `peak_mb`, which measures the parent while the child spends
# the memory, and it is how a box gets OOM-killed by a tool that looked safe -- it is also a
# plausible origin for the withdrawn ">24 GB, cannot be rebuilt" figure.
# It now reports `peak_mb` from `peakBytes` (VmHWM, which the kernel maintains for the whole
# life of the process, and `flagsTable` is a short-lived command) and keeps the final figure
# beside it as `rss_end_mb`, because the gap between the two is the thing worth seeing.
# Verified on that same store after the fix: peak_mb=8097 against an externally sampled 8,097 MB,
# with rss_end_mb=969.
#
# HOW THIS CATCHES A REGRESSION. The discriminating check is the FIELD, not a number: reverting
# to the end-of-run figure brings back `rss_mb=`, which this fails on, and removes `peak_mb=`,
# which this requires. The ordering check (peak >= end) holds either way and is here only to
# catch a peak that is plainly wrong. Deliberately NOT asserted: that the reported peak exceeds
# one sampled from outside. VmHWM rises monotonically and this fixture rebuilds in under a
# second, so an external sampler catches an early value (9 MB against a 67 MB finish on this
# fixture) and the comparison would read as evidence while checking nothing. The gap is real but
# only on a real store, where it was verified directly: peak_mb=8097 against an externally
# sampled 8,097 MB, with rss_end_mb=969.
#
# Usage: tools/fuzz/regress/flags_table_peak.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] || { echo "setup: no mochi at $M"; exit 2; }
[ -x "$D" ] || { echo "setup: no mochid at $D"; exit 2; }
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; export MOCHI_DISK_FLOOR

mkdir -p "$T/S" "$T/src" || exit 2
i=0
while [ $i -lt 40 ]; do i=$((i+1)); printf 'f%s l1\nf%s l2\nf%s l3\n' $i $i $i > "$T/src/f$i.txt"; done
cd "$T/S" || exit 2
$M init >/dev/null 2>&1 || { echo "setup: init failed"; exit 2; }
$M snapshot --agent a --intent "the store" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot failed"; exit 2; }
n=0
while [ $n -lt 60 ]; do
  n=$((n+1)); printf 'f1 l1\nedit %s\n' $n > "$T/src/f1.txt"
  printf 'f2 l1\nalso %s\n' $n > "$T/src/f2.txt"
  $M snapshot --agent a --intent "edit $n" "$T/src" >/dev/null 2>&1 || { echo "setup: snapshot $n failed"; exit 2; }
done
rm -f "$T/S/.mochi-flags"

"$D" flags-table > "$T/ft.log" 2>&1
rc=$?

bad=0
[ "$rc" = 0 ] || { echo "FAIL: flags-table exited $rc"; tail -2 "$T/ft.log"; bad=1; }
[ -s "$T/S/.mochi-flags" ] || { echo "FAIL: no table was written"; bad=1; }
line=$(grep "flags table: loaded" "$T/ft.log" | tail -1)
[ -n "$line" ] || { echo "FAIL: flags-table logged no 'loaded' line"; bad=1; }

peak=$(printf '%s' "$line" | sed -n 's/.* peak_mb=\([0-9]*\).*/\1/p')
endv=$(printf '%s' "$line" | sed -n 's/.* rss_end_mb=\([0-9]*\).*/\1/p')
[ -n "$peak" ] || { echo "FAIL: the line has no peak_mb= field: $line"; bad=1; }
[ -n "$endv" ] || { echo "FAIL: the line has no rss_end_mb= field: $line"; bad=1; }
case "$line" in *" rss_mb="*)
  echo "FAIL: the line still carries the old rss_mb= field, which was the end and not the peak"; bad=1 ;; *) ;; esac

if [ -n "$peak" ] && [ -n "$endv" ]; then
  [ "$peak" -ge "$endv" ] || { echo "FAIL: peak_mb=$peak is below rss_end_mb=$endv"; bad=1; }
  echo "  (this fixture: peak_mb=$peak rss_end_mb=$endv; the gap only shows on a real store,"
  echo "   where it was 8,097 against 969 -- what this pins here is the field, not the size)"
fi

[ "$bad" = 0 ] || exit 1
echo "PASS flags table peak: the line reports peak_mb (VmHWM) with rss_end_mb beside it, and no longer the end-of-run rss_mb"
