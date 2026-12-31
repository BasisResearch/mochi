#!/bin/sh
# The forge's pages must stay small however big a project is. On 2026-12-29 mochi's was 17.4 MB,
# 13.8 MB of it every landing's read set; without those it was still 3.4 MB, and the project
# list 2.7 MB, with every change and file inside. Now a page embeds a summary and its newest
# changes, and fetches the rest. Here a project has 3000 files, and 40 landings that read 300
# files each and say a lot: both pages, whole, must stay under LIMIT, and what they leave out
# must be in the files they fetch, as `mochi forge site` has it.
# Usage: tools/fuzz/regress/forge_page_size.sh [MOCHI]
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
M=${1:-$R/spec/.lake/build/bin/mochi}
LIMIT=300000
T=$(mktemp -d); D=; trap '[ -z "$D" ] || kill "$D"; rm -rf "$T"' EXIT
export MOCHI_DISK_FLOOR=0
mkdir -p "$T/m"
d=0; while [ $d -lt 10 ]; do
  P=$T/src/a-directory-with-a-long-name/deep-$d; mkdir -p "$P"
  i=0; while [ $i -lt 300 ]; do echo $i > "$P/a-file-with-quite-a-long-name-number-$i.txt"; i=$((i + 1)); done
  d=$((d + 1))
done
echo '# A project' > "$T/src/README.md"
cd "$T/m"
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$R/spec/.lake/build/bin/mochid" \
  --store "." --source "$T/src" --env "$T/0.env" >/dev/null || exit 1
. "$T/0.env"
# A local landing walks the whole store each time, so the daemon makes these.
PORT=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
"$R/spec/.lake/build/bin/mochid" serve --port "$PORT" >"$T/daemon.log" 2>&1 & D=$!
n=0; until grep -q 'ready on' "$T/daemon.log"; do
  n=$((n + 1)); [ $n -lt 300 ] && kill -0 "$D" || { cat "$T/daemon.log"; exit 1; }; sleep .1
done
"$M" workspace new w --base head --remote "http://127.0.0.1:$PORT" >/dev/null
LONG=$(printf 'a long account of the change %.0s' $(seq 100))
i=0; while [ $i -lt 40 ]; do
  echo "edit $i" > ws/w/own.txt
  (cd ws/w && find a-directory-with-a-long-name/deep-0 -type f) > ws/w/.mochi/reads
  "$M" land --agent w --intent "edit $i: $LONG" w --remote "http://127.0.0.1:$PORT" >/dev/null; i=$((i + 1))
done
kill "$D"; wait "$D" || :; D=
"$M" forge site > "$T/site.json"
MOCHI_BIN=$M python3 -B "$R/tools/forge_site.py" "$T/out" p="$T/m" --front p --replay-flags > "$T/build.log" 2>&1 || {
  cat "$T/build.log"; echo "FAIL: the site did not build"; exit 1; }
python3 -B - "$T" "$LIMIT" <<'PY'
import json, re, sys
from pathlib import Path
top, limit = Path(sys.argv[1]), int(sys.argv[2])
here, truth = top / "out/p", json.loads((top / "site.json").read_text())
bundle, bad, sizes = truth["bundle"], [], []
for name in ("p/index.html", "index.html"):
    page = (top / "out" / name).read_text()
    data = json.loads(re.search(r'<script id="forge-data" type="application/json">(.*?)</script>', page, re.S).group(1))
    sizes.append(len(page.encode()))
    if sizes[-1] > limit:
        whole = data["forge"] or data["projects"][0]
        parts = sorted(((len(json.dumps(v)), k) for k, v in whole.items()), reverse=True)
        bad.append(f"{name} is {sizes[-1]} bytes, over {limit}; largest: {parts[:3]}")
if bad:
    sys.exit("FAIL: " + "; ".join(bad))
listed = data["projects"][0]
forge = json.loads(re.search(r'<script id="forge-data" type="application/json">(.*?)</script>',
                             (here / "index.html").read_text(), re.S).group(1))["forge"]


def part(name):
    return json.loads((here / "part" / (name + ".json")).read_text())


# what the page says of itself
counts = forge["counts"]
assert listed["counts"] == counts
assert (counts["changes"], counts["landed"], counts["files"]) == (len(bundle["changes"]), 41, 3002 + 6), counts
newest = sorted(c["id"] for c in bundle["changes"])[-30:]
assert [c["id"] for c in forge["recent"]["changes"]] == newest
# every change and landing, whole, in its block
blocks = [part("changes/" + f.stem) for f in (here / "part/changes").iterdir()]
got = {c["id"]: c for b in blocks for c in b["changes"]}
assert got == {c["id"]: c for c in bundle["changes"]}, "the blocks do not hold the changes"
reads = {x["change"]: x["reads"] for x in truth["landings"]}
assert sum(len(r) == 300 for r in reads.values()) == 40, "the fixture's landings do not carry their reads"
assert {x["change"]: x["reads"] for b in blocks for x in b["landings"]} == {c: len(r) for c, r in reads.items()}
for c, r in reads.items():
    f = here / f"reads/{c}.json"
    assert (json.loads(f.read_text())["reads"] if r else []) == r, f"reads/{c}.json differs"
# every file, by walking the listings from the one in the page
paths, todo = [], [("", forge["root"])]
while todo:
    d, listing = todo.pop()
    for e in listing["entries"]:
        p = f"{d}/{e['name']}" if d else e["name"]
        if e["dir"]:
            todo.append((p, part(f"dir/{p}/_dir")))
        else:
            paths.append(p)
            assert e["size"] is not None and e["history"], (p, e)
assert sorted(paths) == part("paths")["paths"] == sorted("/".join(f["path"]) for f in bundle["files"])
print(f"forge_page_size: ok (project page {sizes[0]} bytes, project list {sizes[1]}, limit {limit})")
PY
