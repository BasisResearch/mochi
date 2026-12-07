#!/bin/sh
# Fetch the experiment's task sources at pinned commits into tools/experiment/data/
# (gitignored; see LICENSES.md for why nothing is vendored). Light: two shallow clones.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
DATA="$HERE/data"
mkdir -p "$DATA"
fetch() { # name url commit
  if [ ! -d "$DATA/$1/.git" ]; then git clone -q --filter=blob:none "$2" "$DATA/$1"; fi
  git -C "$DATA/$1" fetch -q origin "$3" 2>/dev/null || true
  git -C "$DATA/$1" checkout -q "$3"
  test "$(git -C "$DATA/$1" rev-parse HEAD)" = "$3" || { echo "fetch: $1 is not at $3" >&2; exit 1; }
  echo "fetch: $1 at $3"
}
fetch cooperbench https://github.com/cooperbench/CooperBench 63b9d44d9f39a02fccf5bf0052db48a917a011fd
fetch stale-bench https://github.com/illinoisdata/STALE-bench f7bc831e4eff08b9652acd893553824636ae3985
