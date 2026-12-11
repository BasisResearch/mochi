#!/bin/sh
# Build and run the mmap shim's ASan/UBSan harness (tools/mmap/mmap_asan.c) with
# the system compiler against Lean's shared runtime. Usage: mmap_asan.sh SPECDIR OUTDIR [FILES...]
set -eu
spec=$1; out=$2; shift 2
lean=${LEAN_PREFIX:-$(lean --print-prefix)}
cc=${CC:-gcc}
mkdir -p "$out"
$cc -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all \
  -I "$lean/include" "$(dirname "$0")/mmap_asan.c" "$spec/c/mochi_mmap.c" \
  -L "$lean/lib/lean" -lleanshared -Wl,-rpath,"$lean/lib/lean" -o "$out/mmap_asan"
mkdir -p "$out/rnd"
"$out/mmap_asan" random 2000 "$out/rnd"
"$out/mmap_asan" live "$out/rnd"
[ $# -eq 0 ] || "$out/mmap_asan" "$@"
