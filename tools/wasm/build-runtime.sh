#!/usr/bin/env bash
# Build the Lean v4.34.1 runtime (libleanrt) for wasm32 with emscripten.
# Single-threaded (no -pthread: a plain static page cannot get
# SharedArrayBuffer without COOP/COEP headers), no GMP (Lean's own mpz), no
# mimalloc, no libuv (LEAN_EMSCRIPTEN compiles it out). See docs/wasm-spike.md.
# usage: build-runtime.sh LEAN4_SRC LIBUV_SRC OUT_DIR   (libuv v1.48.0: headers only)
set -euo pipefail
SRC=$1/src; UV=$2/include; OUT=$3; HERE=$(cd "$(dirname "$0")" && pwd)
TC=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1}
mkdir -p "$OUT/include/lean" "$OUT/obj"
cp "$SRC/include/lean/"*.h "$OUT/include/lean/"
cp "$TC/include/lean/version.h" "$OUT/include/lean/"
cat > "$OUT/include/lean/config.h" <<'H'
#pragma once
#include <lean/version.h>
#define LEAN_IS_STAGE0 0
H
echo '#define LEAN_GITHASH "wasm-spike"' > "$OUT/include/githash.h"
FLAGS=(-O3 -std=c++20 -DLEAN_EMSCRIPTEN -DNDEBUG -fwasm-exceptions
       -I"$OUT/include" -I"$UV" -I"$SRC" -I"$SRC/include" -Wno-everything -include mutex)
objs=()
# runtime/uv/*.cpp (async libuv bindings: sockets, timers, signals) are left out;
# their emscripten stubs no longer compile, and nothing Mochi runs uses them.
for f in "$SRC"/runtime/*.cpp; do
  rel=${f#$SRC/runtime/}; o="$OUT/obj/${rel//\//_}.o"
  if [[ ! -f $o || $f -nt $o ]]; then
    em++ "${FLAGS[@]}" -c "$f" -o "$o" || { echo "FAILED: $rel"; continue; }
  fi
  objs+=("$o")
done
emcc -O3 -I"$UV" -c "$HERE/uv_stubs.c" -o "$OUT/obj/uv_stubs.o"
objs+=("$OUT/obj/uv_stubs.o")
rm -f "$OUT/libleanrt.a"
emar rcs "$OUT/libleanrt.a" "${objs[@]}"
echo "built $OUT/libleanrt.a (${#objs[@]} objects)"
