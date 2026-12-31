#!/bin/sh
# Compare the cached renderer with the complete site, including a rename,
# cross-file Lean name resolution, binary bytes and an unrelated cache.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
M=${1:-$R/spec/.lake/build/bin/mochi}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
export MOCHI_DISK_FLOOR=0
mkdir -p "$T/m" "$T/src/docs" "$T/src/lib"
cd "$T/m"
printf '# Demo\n\nA small fixture.\n' > "$T/src/README.md"
printf '\000\377\n' > "$T/src/binary"
printf '```tcb-files\nspec/\n```\n' > "$T/src/docs/TCB.md"
printf 'namespace A\ndef support := 1\nend A\n' > "$T/src/lib/One.lean"
printf 'open A\ndef uses := support + extra\n' > "$T/src/lib/Two.lean"

compare() {
  "$M" forge site --no-flags --lines > "$T/reference"
  "$M" forge site-inc --no-flags --lines --cache "$T/cache" --cache-out "$T/cache" > "$T/result" 2>"$T/log"
  cmp "$T/reference" "$T/result"
}
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$R/spec/.lake/build/bin/mochid" \
  --store "." --source "$T/src" --env "$T/0.env" >/dev/null || exit 1
. "$T/0.env"
compare
compare
grep '0/11 files' "$T/log"
grep '0 diffs' "$T/log"
"$M" workspace new w --base head >/dev/null
printf 'def extra := 2\n' >> ws/w/lib/One.lean
"$M" land --agent w --intent "Add extra" w >/dev/null
compare
grep '1/11 files' "$T/log"
grep '1 diffs' "$T/log"
mv ws/w/lib/One.lean ws/w/lib/Renamed.lean
rm ws/w/binary
"$M" land --agent w --intent "Move and remove" w >/dev/null
compare
printf 'invalid cache' > "$T/cache"
compare
MOCHI_BIN="$M" python3 -B "$R/tools/forge_site.py" "$T/out" p="$T/m" --cache "p=$T/cache"
"$M" forge histories-path > "$T/hist"
python3 - "$T" <<'PY'
import json,sys
from pathlib import Path
t = Path(sys.argv[1])
out = t/'out/p'
with (t/'reference').open() as f:
    head = json.loads(next(f))
    assert json.loads((out/'bundle.json').read_bytes()) == head['bundle']
    for line in f:
        row = json.loads(line)
        assert json.loads((out/f"change/{row['change']}.json").read_bytes()) == row
for b in head['bundle']['blames']:
    p = b['path']
    assert json.loads((out/'blame'/(p+'.json')).read_bytes()) == b
    assert (out/'raw'/p).read_bytes() == (t/'m/ws/w'/p).read_bytes()
for item in json.loads((t/'hist').read_bytes())['histories']:
    path = item['path']
    if not path:
        continue
    part = json.loads((out/'part/dir'/Path(*path[:-1])/'_dir.json').read_bytes())
    ent = next(x for x in part['entries'] if x['name'] == path[-1])
    if not ent['dir']:
        assert ent['history'] == item['changes']
PY

# A second store can reuse every numeric id while changing its content.
mkdir "$T/other"
cd "$T/other"
printf 'another root\n' > "$T/src/README.md"
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$R/spec/.lake/build/bin/mochid" \
  --store "." --source "$T/src" --env "$T/1.env" >/dev/null || exit 1
. "$T/1.env"
compare
# Damage the first record but preserve the version and directory.
printf 'bad bytes' | dd of="$T/cache" bs=1 seek=12 conv=notrunc 2>/dev/null
compare
