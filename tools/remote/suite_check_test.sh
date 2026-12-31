#!/bin/sh
# mochi-suite-check end to end against a real daemon: it checks out each numbered head,
# runs that revision's tools/fuzz/regress/run_all.sh, and publishes a per-head verdict.
#
# run_all.sh here is a STUB inside the store, so the case takes seconds. What is under
# test is the runner -- which heads it picks, what it publishes, what it reuses -- not the
# suite itself, which has its own 55 gates.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); SPID=
cleanup() { if [ -n "$SPID" ]; then kill "$SPID" 2>/dev/null || :; wait "$SPID" 2>/dev/null || :; fi; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $*"; exit 1; }
ok() { printf '  ok   %s\n' "$1"; }
export MOCHI_DISK_FLOOR=0 MOCHI_CACHE="$T/cache"
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT

PORT=$(python3 "$R/tools/remote/free_port.py")
mkdir -p "$T/bin" "$T/src/tools/fuzz/regress" "$T/store" "$T/www" "$T/work"
printf 'tok\n' > "$T/token"
# the stub suite the runner will find inside each checkout
cat > "$T/src/tools/fuzz/regress/run_all.sh" <<'GATE'
#!/bin/sh
if [ -f "$MOCHI_SUITE_TEST_FAIL" ]; then
  echo "PASS: one.sh"
  echo "FAIL: wsrm_discards_unlanded.sh"
  echo "fuzz regressions: 1 passed, 0 still failing as expected, 1 failed"
  exit 1
fi
echo "PASS: one.sh"
echo "PASS: two.sh"
echo "fuzz regressions: 2 passed, 0 still failing as expected, 0 failed"
GATE
chmod +x "$T/src/tools/fuzz/regress/run_all.sh"
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$D" \
  --store "$T/store" --source "$T/src" --env "$T/genesis.env" >/dev/null || exit 1
. "$T/genesis.env"
cp "$R/tools/checked_history.py" "$R/tools/site/mochid/mochi-project-env" "$R/tools/site/mochid/mochi-suite-check" "$T/bin/"
# mochi-project-env resolves a project through `$BIN/mochid projects list`, not by
# reading the registry directory, so the fixture needs both binaries in its bin
cp "$M" "$T/bin/mochi"; cp "$D" "$T/bin/mochid"
{ printf 'mochi 7901 kirancodes/mochi main\n'; printf 'demo %s private/repo main\n' "$PORT"; } > "$T/reg"
(cd "$T/store" && exec "$D" serve --port "$PORT" --token-file "$T/token") > "$T/serve.log" 2>&1 & SPID=$!
i=0
until curl -fsS -o /dev/null "http://127.0.0.1:$PORT/api" 2>/dev/null; do
  i=$((i+1)); [ "$i" -lt 200 ] || { cat "$T/serve.log"; fail "daemon did not start"; }; sleep 0.05
done

run() {
  MOCHI_BIN_DIR="$T/bin" MOCHI_PROJECTS="$T/reg" MOCHI_WWW="$T/www" \
  MOCHI_SUITE_WORK="$T/work" MOCHI_TOKEN_FILE="$T/token" MOCHI_SUITE_STORE="$T/store" \
  MOCHI_SUITE_SETTLE_TRIES="${SETTLE:-1}" MOCHI_SUITE_SETTLE_WAIT_S=0 \
  MOCHI_SUITE_TEST_FAIL="${1:-/nonexistent}" \
  sh "$T/bin/mochi-suite-check" demo
}
page="$T/www/statements/demo-suite.json"
field() { python3 -c "import json,sys;rows=json.load(open(sys.argv[1]));print(json.dumps([{k:r.get(k) for k in ('at','ok','failed','running')} for r in rows]))" "$1"; }

# 1. a head with no verdict is run, and the verdict says it passed
run > "$T/out1" 2>&1 || fail "first run exited nonzero: $(tail -3 "$T/out1")"
[ -f "$page" ] || fail "no verdict page was written"
grep -q 'the suite passed' "$T/out1" || fail "the run did not report a pass: $(tail -3 "$T/out1")"
python3 - "$page" <<'PY' || exit 1
import json,sys
rows=[r for r in json.load(open(sys.argv[1])) if not r.get('running')]
assert rows, "only running rows were published"
assert rows[-1]['ok'] is True, rows[-1]
assert rows[-1]['failed'] == [], rows[-1]
assert isinstance(rows[-1]['at'], int), rows[-1]
PY
ok "a new head is run and published as a pass"

# 2. the same head is NOT run again
run > "$T/out2" 2>&1 || fail "second run exited nonzero"
grep -q 'not running it again' "$T/out2" || fail "the second run did not reuse: $(tail -3 "$T/out2")"
before=$(field "$page"); ok "an already-verdicted revision is not run again"

# 3. a failing suite publishes ok=false AND names the gate
: > "$T/failmark"
rm -f "$page"
run "$T/failmark" > "$T/out3" 2>&1 && fail "a failing suite should exit nonzero"
grep -q 'wsrm_discards_unlanded.sh' "$T/out3" || fail "the failing gate was not named: $(tail -3 "$T/out3")"
python3 - "$page" <<'PY' || exit 1
import json,sys
rows=[r for r in json.load(open(sys.argv[1])) if not r.get('running')]
assert rows[-1]['ok'] is False, rows[-1]
assert 'wsrm_discards_unlanded.sh' in rows[-1]['failed'], rows[-1]
PY
ok "a failing suite is published as a failure, naming the gate"

# 4. C31-R-statements-trigger-race: a run must not conclude from ONE empty frontier that
#    there is nothing to do. The log FILE is appended before the daemon's published view
#    catches up, and the path unit never fires twice for one change -- that is how the
#    statement checker lost 2066 on 2026-12-24 (log 02:36:31, unit 02:36:34, frontier
#    still the older one, no verdict until the service was started by hand an hour later).
#    The settle shows in the FIRST run too: once its head is done the frontier is empty.
grep -q 'may have raced the landing that triggered it' "$T/out1" \
  || fail "the run exited on the first empty frontier instead of looking again: $(tail -3 "$T/out1")"
ok "an empty frontier makes the run look again, not exit (the 2066 race)"

# and with the settle disabled it exits at once -- the behaviour that lost 2066
rm -f "$page"
SETTLE=0 run > "$T/out5" 2>&1 || fail "the no-settle run exited nonzero"
grep -q 'may have raced' "$T/out5" && fail "the settle ran although it was disabled"
ok "and with the settle disabled it exits at once, as it did when 2066 was missed"

# 5. a private project writes nothing at all (board H12)
{ printf 'mochi 7901 kirancodes/mochi main\n'; printf 'demo %s private/repo main private\n' "$PORT"; } > "$T/reg"
rm -f "$page"
run > "$T/out4" 2>&1 || fail "the private case should exit 0"
grep -q 'private (registry); no suite page' "$T/out4" || fail "the private refusal was not reported"
[ ! -f "$page" ] || fail "a private project wrote a public suite page"
ok "a private project writes no public page and exits 0"

echo "suite_check_test: ok"
