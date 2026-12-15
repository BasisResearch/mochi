#!/usr/bin/env bash
# Run mochifuzz with the fill-the-disk fault, on a file system that is safe to
# fill: a small tmpfs made inside a user namespace with bubblewrap, so nothing
# on the real disk can run out of space.  Needs no root.
#
#   tools/fuzz/diskfull.sh [SEED_FROM] [SEED_TO] [STEPS] [SIZE_BYTES]
#
# The traces are copied back out to $FUZZ_KEEP (default .worker/c27-fuzz/diskfull).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
FROM=${1:-301}; TO=${2:-310}; STEPS=${3:-45}; SIZE=${4:-268435456}
KEEP=${FUZZ_KEEP:-$HERE/../../../../.worker/c27-fuzz/diskfull}
MNT=$HERE/../../../../.worker/c27-fuzz/small
mkdir -p "$MNT" "$KEEP"
MNT=$(cd "$MNT" && pwd); KEEP=$(cd "$KEEP" && pwd)

exec bwrap --dev-bind / / --size "$SIZE" --tmpfs "$MNT" \
  /usr/bin/env bash -c '
set -u
export FUZZ_OUT="'"$MNT"'/fz"
# `workspace new` refuses below MOCHI_DISK_FLOOR (default 10 GB), which a small
# tmpfs is always below; the point of this run is the store, not that guard.
export MOCHI_DISK_FLOOR=1M
export FUZZ_TRACES="'"$KEEP"'"
mkdir -p "$FUZZ_OUT"
df -h "$FUZZ_OUT" | tail -1
python3 -u "'"$HERE"'/mochifuzz.py" sweep --from '"$FROM"' --to '"$TO"' \
  --steps '"$STEPS"' --users 3 --faults 1 --diskfull --keep-going \
  --allow "refusal-no-effect: refresh refused"
rc=$?
cp "$FUZZ_OUT"/trace-*.json "'"$KEEP"'/" 2>/dev/null
echo "traces in '"$KEEP"'"
exit $rc
'
