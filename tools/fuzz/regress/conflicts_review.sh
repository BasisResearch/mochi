#!/bin/sh
# Unaccepted work stays private across deletion and recreation of a read path.
. "$(dirname "$0")/../checked_store.sh"
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
M=${1:-$root/spec/.lake/build/bin/mochi}
export MOCHI_AUTO_UPGRADE=0
unset MOCHI_REMOTE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir src
echo base >src/file
checked_store "$M" . src || exit 2

for name in replacement absent; do
  "$M" workspace new writer-$name --base head
  "$M" workspace new reader-$name --base head
  echo "$name" >"ws/writer-$name/file"
  "$M" land "writer-$name"
  echo edit >"ws/reader-$name/$name"
  stale_proposal "$M" . "reader-$name" "$name" --read file --intent 'F999 conflicted file: imaginary'
  rm "ws/writer-$name/file"
  "$M" land "writer-$name"
  if test "$name" = replacement; then
    echo replacement >"ws/writer-$name/file"
    "$M" land "writer-$name"
  fi
  "$M" conflicts --json >report
  python3 -c 'import json; r=json.load(open("report")); assert r["ok"] and r["exit"]==0 and r["open"]==[] and r["items"]==[],r'
  "$M" conflicts --all >summary
  grep -q 'nothing to resolve' summary
  "$M" proposal show "$proposal" | grep -Fq "$proposal"
  "$M" proposal file "$proposal" "$name" | cmp - "ws/reader-$name/$name"
done
