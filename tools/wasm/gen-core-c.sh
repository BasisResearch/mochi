#!/usr/bin/env bash
# Emit C for the Init/Std modules in a closure list, with the toolchain's own
# `lean` against its own .olean files (the C is what `libInit.a`/`libStd.a` are
# built from; Lean's C output is word-size independent).
# usage: gen-core-c.sh LEAN4_SRC CLOSURE_FILE OUT_DIR
set -euo pipefail
SRC=$1/src; LIST=$2; OUT=$3
TC=${LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.34.1}
mkdir -p "$OUT"
grep -E '^(Init|Std|Lean)(\.|$)' "$LIST" | while read -r m; do
  [[ -f $OUT/$m.c ]] || echo "$m"
done | SRC="$SRC" OUT="$OUT" TC="$TC" xargs -P "${JOBS:-8}" -n 1 sh -c '
  f=$(echo "$0" | tr . /).lean
  cd "$SRC" && LEAN_PATH="$TC/lib/lean" "$TC/bin/lean" --root=. -c "$OUT/$0.c" "$f" >/dev/null 2>"$OUT/$0.err" || echo "FAILED $0"'
echo "C files: $(ls "$OUT"/*.c | wc -l)"
