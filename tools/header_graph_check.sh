#!/bin/sh
# C15b differential check: the import graph `mochi land` reads from the headers
# (HeaderGraph.lean) contains every edge of Lake's (`lake query +M:imports`, via
# tools/lake_imports.py) on a real workspace. Usage: tools/header_graph_check.sh [WS]
# (default: this checkout; after `lake build`).
set -e
R=$(cd "$(dirname "$0")/.." && pwd); WS=${1:-$R}
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/ws"; cp -c -R "$WS"/. "$T/ws/" 2>/dev/null || cp -R "$WS"/. "$T/ws/"
rm -f "$T/ws/.mochi/imports"
(cd "$R/spec" && lake env lean --run ../tools/header_graph_run.lean "$T/ws") > "$T/header"
python3 "$R/tools/lake_imports.py" "$T/ws" >/dev/null
python3 - "$T/ws/.mochi/imports" "$T/header" <<'PY'
import sys
def edges(f):
    out = set()
    for l in open(f):
        ps = l.rstrip('\n').split('\t')
        if ps and ps[0]: out |= {(ps[0], q) for q in ps[1:]}
    return out
lake, hdr = edges(sys.argv[1]), edges(sys.argv[2])
missing = lake - hdr
print(f"header_graph_check: Lake {len(lake)} edges, headers {len(hdr)} edges, "
      f"{len(missing)} of Lake's missing, {len(hdr - lake)} extra")
for e in sorted(missing)[:20]: print("  missing", e)
sys.exit(1 if missing else 0)
PY
