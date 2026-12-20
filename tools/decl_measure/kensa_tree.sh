#!/usr/bin/env bash
# Walk the Kensa forge tree one directory at a time, emitting "inode<TAB>path".
# One request at a time, as the lead asked; the tree endpoints are cheap reads
# and do not replay the store the way `mochi show --at` does.
set -uo pipefail
BASE="https://mochi.kirancodes.me/kensa/api/forge/tree"
out="$1"; : > "$out"
walk() {
  local dir="$1"
  local body
  body=$(curl -s --max-time 120 "$BASE/$dir" 2>/dev/null) || return 0
  echo "$body" | jq -r --arg d "$dir" '.entries[]? |
    if .dir then "D\t\($d)/\(.name)" else "F\t\(.inode)\t\($d)/\(.name)" end' 2>/dev/null |
  while IFS=$'\t' read -r kind a b; do
    if [ "$kind" = "F" ]; then
      printf '%s\t%s\n' "$a" "${b#/}" >> "$out"
    else
      walk "${a#/}"
    fi
  done
}
walk ""
