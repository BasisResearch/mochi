#!/usr/bin/env bash
# Compile MochiWasm's module closure (Init/Std C from gen-core-c.sh, Mochi C
# from `lake build mochiwasm`) plus the glue with emcc, and link against the
# wasm runtime from build-runtime.sh.
# usage: build-wasm.sh CLOSURE_FILE CORE_C_DIR RUNTIME_DIR OUT_DIR
set -euo pipefail
LIST=$1; CORE=$2; RT=$3; OUT=$4
HERE=$(cd "$(dirname "$0")" && pwd); SPEC=$HERE/../../spec
OPT=${OPT:--O2}
NAMES=${NAMES---profiling-funcs}  # NAMES= (empty) drops function names
CFLAGS=($OPT -DNDEBUG -fwasm-exceptions -I"$RT/include" -Wno-everything)
mkdir -p "$OUT/obj"
srcs=()
while read -r m; do
  case $m in
    Init|Init.*|Std|Std.*) srcs+=("$CORE/$m.c");;
    *) srcs+=("$SPEC/.lake/build/ir/$(echo "$m" | tr . /).c");;
  esac
done < "$LIST"
srcs+=("$SPEC/c/mochi_wasm.c")
printf '%s\n' "${srcs[@]}" | OUT="$OUT" xargs -P "${JOBS:-10}" -n 1 sh -c '
  o="$OUT/obj/$(echo "$0" | tr / _).o"
  if [ ! -f "$o" ] || [ "$0" -nt "$o" ]; then emcc '"${CFLAGS[*]}"' -c "$0" -o "$o" || echo "FAILED $0"; fi'
objs=(); for s in "${srcs[@]}"; do objs+=("$OUT/obj/$(echo "$s" | tr / _).o"); done
EXPORTS='["_main","_mochi_js_init","_mochi_js_load","_mochi_js_query","_mochi_js_ckpt","_mochi_js_unload","_mochi_js_index","_mochi_js_out","_mochi_js_out_len","_malloc","_free"]'
LFLAGS=($OPT $NAMES -fwasm-exceptions -sALLOW_MEMORY_GROWTH=1 -sMAXIMUM_MEMORY=4GB -sSTACK_SIZE=8MB
  -sEXPORTED_FUNCTIONS="$EXPORTS" -sEXPORTED_RUNTIME_METHODS='["HEAPU8","UTF8ToString","stringToUTF8","lengthBytesUTF8","callMain"]'
  -sMODULARIZE=1 -sEXPORT_NAME=MochiWasm -sINVOKE_RUN=0 -sEXIT_RUNTIME=0)
# node build: real files through NODERAWFS, for the benchmark driver
em++ "${LFLAGS[@]}" -sNODERAWFS=1 -sENVIRONMENT=node "${objs[@]}" "$RT/libleanrt.a" -o "$OUT/mochi-node.js"
# browser build: no file system needed (bytes are passed in)
em++ "${LFLAGS[@]}" -sENVIRONMENT=web,worker,node "${objs[@]}" "$RT/libleanrt.a" -o "$OUT/mochi-web.js"
ls -la "$OUT"/*.wasm "$OUT"/*.js
