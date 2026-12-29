#!/bin/sh
# A causal review must outlive every inode it read. Exercise the real
# journal, command exits, refresh and resolve, including a missing path.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
M=${1:-$root/spec/.lake/build/bin/mochi}
export MOCHI_TELEMETRY=0 MOCHI_AUTO_UPGRADE=0
unset MOCHI_REMOTE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir src
echo base >src/file
"$M" init
"$M" snapshot src

# Each case starts on the current head. Landing on a numbered base keeps
# the reader concurrent with the writer even if auto-refresh is enabled.
review() {
  caseName=$1
  "$M" workspace new "$caseName-w" --base head
  base=$(cat "ws/$caseName-w/.mochi/base")
  "$M" workspace new "$caseName-r" --base "$base"
  echo "$caseName" >"ws/$caseName-w/file"
  "$M" land "$caseName-w"
  echo edit >"ws/$caseName-r/$caseName"
  code=0
  "$M" land --read file --intent 'words in an intent
F999 conflicted file: imaginary' "$caseName-r" || code=$?
  test "$code" = 3
  id=L$(cat "ws/$caseName-r/.mochi/base")
  "$M" conflicts --json >report
  python3 - "$id" <<'PY'
import json,sys
r=json.load(open('report'))
assert r['ok'] and r['exit']==0 and r['open']==[sys.argv[1]], r
PY
  "$M" conflicts >summary
  grep -q "^$id flagged:" summary
  if grep -q 'conflicted file' summary; then exit 1; fi
  "$M" workspace new "$caseName-x" --base head
  x="$caseName-x"
  rm "ws/$x/file"
  "$M" land "$x"
  if test "$caseName" = replacement; then
    echo replacement >"ws/$x/file"
    "$M" land "$x"
  fi
  "$M" conflicts --json >report
  grep -Fq "\"open\":[\"$id\"]" report
  "$M" resolve "$id" --workspace "$x"
  "$M" conflicts --json >report
  grep -Fq '"open":[]' report
  if test "$caseName" = replacement; then
    rm "ws/$x/file"
    "$M" land "$x"
  fi
  echo next >"ws/$x/file"
  "$M" land "$x"
  "$M" conflicts --json >after
  python3 - "$id" <<'PY'
import json,sys
def receipt(path):
    r=json.load(open(path))
    assert not r['open'] and r['exit']==0,r
    return next(i['resolved_by'] for i in r['items'] if i['id']==sys.argv[1])
before=receipt("report")
assert before is not None and before==receipt("after")
PY
  "$M" conflicts --all >history
  grep -q 'resolved by change' history
  "$M" conflicts >summary
  grep -q 'nothing to resolve' summary
}
review replacement
review absent

