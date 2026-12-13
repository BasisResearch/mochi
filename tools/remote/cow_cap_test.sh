#!/bin/sh
set -eu
case "$(uname -s)" in Linux) ;; *) echo 'cow cap test: Linux sampler only'; exit 0 ;; esac
COW_ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
COW_LEAN_PREFIX=$(cd "$COW_ROOT/spec" && lake env lean --print-prefix)
COW_TMP=$(mktemp -d "${TMPDIR:-/tmp}/mochi-cow-cap.XXXXXX")
trap 'rm -rf "$COW_TMP"' EXIT HUP INT TERM
"${CC:-cc}" -O2 -ffunction-sections -fdata-sections -Wl,--gc-sections   -I"$COW_LEAN_PREFIX/include" "$COW_ROOT/tools/remote/cow_cap_test.c" -o "$COW_TMP/check"
"$COW_TMP/check"
