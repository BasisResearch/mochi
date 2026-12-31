#!/bin/sh
# C15b with Lake's real import graph. Agent x changes a low module; agent y, on the same
# base, changes only Main.lean, which imports it only transitively and never names anything
# in it. y is not accepted over the change it has not seen, and what y lands after a refresh
# records the whole closure as read: the same set whether the graph comes from Lake
# (tools/lake_imports.py) or from the headers, and Main.lean alone with the graph off.
# Lake's graph of Mochi's own spec/ is checked too, on the sources, without a store.
# Usage: tools/graph_reads_spec_test.sh (after `lake build mochi`; needs lake).
. "$(dirname "$0")/fuzz/checked_store.sh"
set -e
TOOLS=$(cd "$(dirname "$0")" && pwd); SPEC=$(cd "$TOOLS/../spec" && pwd)
M=$SPEC/.lake/build/bin/mochi
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
run() { set +e; out=$("$@" 2>"$T/err"); rc=$?; set -e; }
code() { [ "$rc" = "$1" ] || fail "exit $rc, expected $1: $out $(cat "$T/err")"; }
reads() { printf '%s' "$out" | python3 -c "import json,sys; print(' '.join(sorted(json.load(sys.stdin)['build_reads'])))"; }

mkdir -p own/spec src/app/App
(cd "$SPEC" && find . -path ./.lake -prune -o \( -name '*.lean' -o -name lean-toolchain -o -name lake-manifest.json \) -print) |
  while read -r f; do mkdir -p "own/spec/$(dirname "$f")"; cp "$SPEC/$f" "own/spec/$f"; done
mkdir own/.mochi; ln -s "$SPEC/.lake" own/spec/.lake
python3 "$TOOLS/lake_imports.py" own >/dev/null || fail "lake_imports on spec/"
python3 - own/.mochi/imports <<'PY' || fail "Lake's graph of spec/ does not reach Hash.lean from Main.lean"
import sys
graph = {l.split("\t")[0]: l.rstrip("\n").split("\t")[1:] for l in open(sys.argv[1])}
assert len(graph) > 100, len(graph)
seen, todo = set(), ["spec/Main.lean"]
while todo:
    f = todo.pop()
    if f not in seen:
        seen.add(f)
        todo += graph.get(f, [])
assert "spec/Mochi/Impl/Hash.lean" in seen and "spec/Mochi/Impl/Hash.lean" not in graph["spec/Main.lean"]
print(f"spec/: {len(graph)} modules, {len(seen)} files under Main.lean")
PY

cp "$SPEC/lean-toolchain" src/app
sed 's/"mochi"/"app"/' "$SPEC/lake-manifest.json" > src/app/lake-manifest.json
printf 'import Lake\nopen Lake DSL\npackage app\nlean_lib App\nlean_exe app_main where\n  root := `Main\n' > src/app/lakefile.lean
printf 'def low := 1\n' > src/app/App/Low.lean
printf 'import App.Low\ndef mid := low\n' > src/app/App/Mid.lean
printf 'import App.Mid\ndef top := mid\n' > src/app/App/Top.lean
printf 'def aside := 1\n' > src/app/App/Aside.lean
printf 'import App.Low\nimport App.Mid\nimport App.Top\nimport App.Aside\n' > src/app/App.lean
printf 'import App.Top\ndef main : IO Unit := pure ()\n' > src/app/Main.lean
checked_store "$M" . src || fail "genesis"
for w in x y z h; do run $M workspace new $w --base 1; code 0; done
echo '-- C15b test' >> ws/x/app/App/Low.lean
run $M land x --json; code 0; has "$out" '"flags":\["clean"\]'

closure="app/App/Low.lean app/App/Mid.lean app/App/Top.lean app/Main.lean app/lake-manifest.json app/lean-toolchain"
for w in y h z; do
  echo "-- C15b test $w" >> ws/$w/app/Main.lean
  stale_proposal "$M" . $w app/Main.lean || fail "$w landed over a dependency it had not seen"
  run $M refresh $w --json
  [ "$rc" = 0 ] || {   # the others changed the same line of Main.lean: start from main's
    code 3; run $M workspace new "$w.2" --base head; code 0
    echo "-- C15b test $w" >> "ws/$w.2/app/Main.lean"; rm -rf "ws/$w"; w=$w.2; }
  grep -q 'C15b test' ws/$w/app/App/Low.lean || fail "$w does not hold x's change"
  case $w in
    y*) python3 "$TOOLS/lake_imports.py" ws/$w >/dev/null || fail "lake_imports"; rm -rf ws/$w/app/.lake ws/$w/spec/.lake
        want=$closure ;;
    h*) want=$closure ;;                                      # no .mochi/imports: the headers
    z*) printf 'off\n' > ws/$w/.mochi/imports; want=app/Main.lean ;;
  esac
  run $M land $w --json; code 0; has "$out" '"flags":\["clean"\]'
  [ "$(reads)" = "$want" ] || fail "$w: build_reads are [$(reads)], expected [$want]"
  echo "$w: $(reads | wc -w | tr -d ' ') file(s) in the build-graph read set"
done
echo "graph reads: ok"
