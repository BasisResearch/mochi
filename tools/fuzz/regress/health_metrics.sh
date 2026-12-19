#!/bin/sh
# tools/health reads a journal correctly, and says what it cannot tell.
#
# The health view (C31-R-health-view) turns each daemon's journal into per-project
# per-day numbers. Its value depends entirely on reading those lines right, so this
# runs it over a committed fixture whose answers are known by hand and checks the
# ones that would mislead if they were wrong:
#
#   * an unknown-route 404 is NOT a refusal. mochid answered 2,361 requests and
#     refused 37 in a day on the box, of which most were 404s for paths it does not
#     serve; counting those as failures overstates the problems threefold.
#   * a cap refusal is a separate line naming a kind but no request id, so it is
#     counted on its own and NOT attributed to a request.
#   * a refusal the journal ties to no reason comes out `unknown-reason` rather than
#     being quietly dropped or guessed at.
#   * the fixture's slow landing (1,518,248 ms) and capped status (1,801,996 ms) must
#     appear, since those are the shapes an operator is looking for.
#
# Usage: tools/fuzz/regress/health_metrics.sh [MOCHI] [MOCHID]   (python3 only)
set -u
R=$(cd "$(dirname "$0")/../../.." && pwd)
H=$R/tools/health
command -v python3 >/dev/null 2>&1 || { echo "setup: python3 is not on PATH"; exit 2; }
[ -f "$H/mochi_health.py" ] || { echo "setup: no $H/mochi_health.py"; exit 2; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

out=$(python3 "$H/mochi_health.py" --state "$T/state" --journal "$H/fixtures/journal-sample.txt" \
        --project demo --day 2026-12-19 --all --cost --print 2>&1) || {
  echo "FAIL: mochi_health.py exited non-zero"; echo "$out" | head -20; exit 1; }
j=$T/state/rollup-demo-2026-12-19.json
[ -f "$j" ] || { echo "FAIL: no rollup written"; exit 1; }

check() { # check LABEL EXPR
  python3 - "$j" "$2" <<'PY' >/dev/null 2>&1 || { echo "FAIL: $1"; python3 -c "import json,sys;print(json.dumps(json.load(open(sys.argv[1])),indent=1)[:900])" "$j"; exit 1; }
import json, sys
r = json.load(open(sys.argv[1]))
assert eval(sys.argv[2], {"r": r, "sum": sum}), sys.argv[2]
PY
}

check "12 finished-request lines counted"        "r['requests'] == 12"
check "the two unknown-route 404s are not refusals" "r['http_404'] == 2"
check "404s are absent from refusals"            "'http-404' not in r['refusals'] and 'unknown-route' not in r['refusals']"
check "two cap lines counted on their own"       "sum(r['cap_reasons'].values()) == 2"
check "the memory cap names its kind"            "any('memory cap' in k and 'agent:refresh' in k for k in r['cap_reasons'])"
check "the hard-time exit is attributed"         "r['refusals'].get('time cap') == 1"
check "the unattributable refusals say so"       "r['refusals'].get('unknown-reason') == 2"
check "landings: 3 committed, 1 refused"         "r['landings'] == {'committed': 3, 'refused': 1}"
check "all three landings and the slowest kept"  "r['kinds']['agent:land']['count'] == 3 and r['kinds']['agent:land']['max_ms'] == 1800000"
check "the capped status is kept"                "r['kinds']['agent:status']['max_ms'] == 1801996"
check "per-agent counts"                         "r['agents'].get('beta') == 2 and r['agents'].get('delta') == 2"
check "the hard-time line is not a request"      "r['kinds']['agent:status']['count'] == 2"
check "queue depth reaches 10"                   "r['queue']['max'] == 10"

# the rollup must not grow with traffic: folding the same window again doubles the
# counts but must not add any per-request state
before=$(wc -c < "$j")
python3 "$H/mochi_health.py" --state "$T/state" --journal "$H/fixtures/journal-sample.txt" \
  --project demo --day 2026-12-19 --print >/dev/null 2>&1
after=$(wc -c < "$j")
[ "$after" -le $((before + 64)) ] || {
  echo "FAIL: the rollup grew from $before to $after bytes on a second fold, so it keeps per-request state"; exit 1; }

case "$out" in
  *"s CPU over"*) ;;
  *) echo "FAIL: --cost reported no CPU figure"; exit 1 ;;
esac
echo "ok: 12 finished requests, 2 404s apart from 2 cap lines and 2 unattributable refusals; rollup $after bytes after two folds"
exit 0
