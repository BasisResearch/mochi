#!/usr/bin/env bash
# Counterbalance original/direct validators in one native process. Linux, with
# a reflink-capable temporary directory; the source store is only mapped/read.
set -euo pipefail
if [ "$#" -ne 3 ]; then
  echo 'usage: text-bench.sh OBJECTS CANONICAL_INDEX CANONICAL_TEXT_INDEX' >&2
  exit 2
fi
R=$(cd "$(dirname "$0")/../../.." && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp --reflink=always -a "$R/spec" "$T/spec"
cat "$R/tools/diag/c31-boot-reuse/TextBench.lean" > "$T/spec/BootCacheTextBench.lean"
cat >> "$T/spec/lakefile.lean" <<'LAKE'

lean_exe bootcache_text_bench where
  root := `BootCacheTextBench
  moreLinkObjs := #[mochiMmap]
LAKE
export LEAN_NUM_THREADS=6
(cd "$T/spec" && nice lake build bootcache_text_bench > "$T/build.log" 2>&1) || {
  tail -30 "$T/build.log" >&2
  exit 1
}
nice "$T/spec/.lake/build/bin/bootcache_text_bench" "$1" "$2" "$3"
