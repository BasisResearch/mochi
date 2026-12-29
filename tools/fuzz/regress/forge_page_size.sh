#!/bin/sh
# A project's home page must stay small however much its landings read. On 2026-12-29 mochi's
# was 17.4 MB, 13.8 MB of it every landing's read set, and took 9 to 17 s to open.
# Here 40 landings read 300 files each: the page's data must stay under LIMIT, and each read
# set must be in reads/<id>.json, as `mochi forge site` has it.
# Usage: tools/fuzz/regress/forge_page_size.sh [MOCHI]
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
M=${1:-$R/spec/.lake/build/bin/mochi}
LIMIT=150000
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export MOCHI_TELEMETRY=0 MOCHI_DISK_FLOOR=0
mkdir -p "$T/src/some/directory/deep" "$T/m"
i=0; while [ $i -lt 300 ]; do echo $i > "$T/src/some/directory/deep/file-number-$i.txt"; i=$((i + 1)); done
cd "$T/m"
"$M" init >/dev/null
"$M" snapshot --agent setup "$T/src" >/dev/null
"$M" workspace new w --base head >/dev/null
i=0; while [ $i -lt 40 ]; do
  echo "edit $i" > ws/w/own.txt
  (cd ws/w && find some -type f) > ws/w/.mochi/reads
  "$M" land --agent w --intent "edit $i" w >/dev/null; i=$((i + 1))
done
"$M" forge site > "$T/site.json"
MOCHI_BIN=$M python3 -B "$R/tools/forge_site.py" "$T/out" p="$T/m" --replay-flags > "$T/build.log" 2>&1 || {
  cat "$T/build.log"; echo "FAIL: the site did not build"; exit 1; }
python3 -B - "$T" "$LIMIT" <<'PY'
import json, re, sys
from pathlib import Path
top, limit = Path(sys.argv[1]), int(sys.argv[2])
page = (top / "out/p/index.html").read_text()
data = re.search(r'<script id="forge-data" type="application/json">(.*?)</script>', page, re.S).group(1)
if len(data) > limit:
    sizes = sorted(((len(json.dumps(v)), k) for k, v in json.loads(data)["forge"].items()), reverse=True)
    sys.exit(f"FAIL: the home page embeds {len(data)} bytes of data, over {limit}; largest: {sizes[:3]}")
shown = {x["change"]: x["reads"] for x in json.loads(data)["forge"]["landings"]}
want = {x["change"]: x["reads"] for x in json.loads((top / "site.json").read_text())["landings"]}
assert sum(len(r) == 300 for r in want.values()) == 40, "the fixture's landings do not carry their reads"
assert shown == {c: len(r) for c, r in want.items()}, "the page's counts are wrong"
for c, r in want.items():
    f = top / f"out/p/reads/{c}.json"
    assert (json.loads(f.read_text())["reads"] if r else []) == r, f"reads/{c}.json differs"
print(f"forge_page_size: ok ({len(data)} bytes of data, limit {limit})")
PY
