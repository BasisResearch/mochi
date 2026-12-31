#!/bin/sh
# The forge counts `sorry` from Lean's axiom report (`leanfacts sorries`), never from text. On
# 2026-12-29 its progress panel showed one in spec/LeanFacts.lean, which has none: the word was
# in a message broken over two lines. That is kept here, with the file's other uses of it: a
# comment, and the JSON key `("sorry", ax.contains sorryAxName)`.
# Usage: tools/fuzz/regress/forge_sorry.sh [MOCHI]   (leanfacts is found beside it)
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
M=${1:-$R/spec/.lake/build/bin/mochi}
LF=$R/spec/.lake/build/bin/leanfacts
[ -x "$LF" ] || { echo "setup: no leanfacts at $LF (cd spec && lake build leanfacts)"; exit 2; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export MOCHI_DISK_FLOOR=0
S=$T/src/spec; mkdir -p "$S/Mochi" "$T/m"
cp "$R/spec/lean-toolchain" "$S/"
printf 'import Lake\nopen Lake DSL\npackage fixture\nlean_lib Mochi\nlean_lib LeanFacts\n' > "$S/lakefile.lean"
echo 'import Mochi.Real' > "$S/Mochi.lean"
cat > "$S/Mochi/Real.lean" <<'L'
theorem unfinished : 1 + 1 = 2 := by sorry
theorem leansOnIt : 2 = 1 + 1 := unfinished.symm
theorem done : 1 = 1 := rfl
L
cat > "$S/LeanFacts.lean" <<'L'
def sorryAxName : String := "sorryAx"
/-- Says whether a declaration uses sorry. -/
def row (ax : List String) : List (String × Bool) := -- not a sorry
  [("sorry", ax.contains sorryAxName)]
def why (n : String) : String :=
  s!"{n} uses an axiom POLICY-A \
    does not allow (no sorry, no new axioms, no native_decide)"
L
echo 'theorem nobodyBuiltThis : 1 = 1 := by sorry' > "$S/Loose.lean"
touch "$S/pinned"
sed 's/"mochi"/"fixture"/' "$R/spec/lake-manifest.json" > "$S/lake-manifest.json"
cp -R "$S" "$T/build"
(cd "$T/build" && lake build Mochi Mochi.Real LeanFacts && "$LF" sorries . "$T/report" Mochi Mochi.Real LeanFacts) \
  > "$T/lean.log" 2>&1 || { cat "$T/lean.log"; echo "FAIL: no report"; exit 1; }
cd "$T/m"
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$R/spec/.lake/build/bin/mochid" \
  --store "." --source "$T/src" --env "$T/0.env" >/dev/null || exit 1
. "$T/0.env"
"$M" forge site > "$T/site.json"
MOCHI_BIN=$M python3 -B - "$R" "$T" <<'PY'
import json, re, subprocess, sys
from pathlib import Path
root, top = Path(sys.argv[1]), Path(sys.argv[2])
found = json.loads((top / "report").read_text())
(top / "p-sorry.json").write_text(json.dumps(dict(
    at=1, files=["spec/" + f for f in found["files"]],
    sorries=[dict(d, path="spec/" + d["path"]) for d in found["sorries"]])))


def page(*extra):
    out = subprocess.run([sys.executable, "-B", root / "tools/forge_site.py", top / "out", f"p={top / 'm'}", *extra],
                         capture_output=True, text=True)
    assert out.returncode == 0, out.stdout + out.stderr
    data = re.search(r'<script id="forge-data" type="application/json">(.*?)</script>',
                     (top / "out/p/index.html").read_text(), re.S).group(1)
    assert "progress" not in json.loads(data)["forge"], "the page embeds what it should fetch"
    got = json.loads((top / "out/p/part/rest.json").read_text())
    got["counts"] = json.loads(data)["forge"]["counts"]
    return got, {d["dir"]: (d["sorry"], d["unchecked"]) for d in got["progress"]["dirs"]}


text = {d["dir"]: d["sorry"] for d in json.loads((top / "site.json").read_text())["progress"]["dirs"]}
assert text["spec/LeanFacts.lean"] > 0, "the fixture no longer trips the text rule, so it tests nothing"
got, rows = page("--sorry", f"p={top / 'p-sorry.json'}")
assert got["progress"]["sorryAt"] == got["counts"]["sorryAt"] == 1
assert got["counts"]["sorry"] == 2, got["counts"]
assert rows["spec/LeanFacts.lean"] == (0, 0), ("a string and comments were counted", rows)
assert rows["spec/Mochi/Real.lean"] == (2, 0), ("the real one and the theorem resting on it", rows)
assert rows["spec/Loose.lean"] == (0, 1), ("a file Lean did not check must say so", rows)
marks = {(f, d["name"]) for f in ("LeanFacts.lean", "Mochi/Real.lean", "Loose.lean")
         for d in json.loads((top / f"out/p/outline/spec/{f}.json").read_text())["decls"] if d["sorry"]}
assert marks == {("Mochi/Real.lean", "unfinished"), ("Mochi/Real.lean", "leansOnIt")}, marks
assert all(o["path"] != ["spec", "LeanFacts.lean"] and o["path"] != "spec/LeanFacts.lean" for o in got["obligations"])
got, rows = page()
assert got["progress"]["sorryAt"] is None and got["obligations"] == []
assert all(sorry == 0 and unchecked for sorry, unchecked in rows.values()), ("no report, so nothing is claimed", rows)
print("forge_sorry: ok")
PY
