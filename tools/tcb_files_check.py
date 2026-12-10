#!/usr/bin/env python3
"""Check docs/TCB.md's `tcb-files` block (the list the forge's Proofs tab shows,
`Forge.Site.tcbFiles`) against the repository, so the two cannot drift:

* every entry names at least one file (an entry ending in `/` is every file
  under that directory);
* every C file under spec/c/ and vendor/*/c/, and every executable's root
  module in spec/lakefile.lean, is listed, unless TCB.md names it under
  "Test drivers (not shipped)".

Usage: tools/tcb_files_check.py [REPO]   (exit 1 and a list on failure)
"""
import os, re, sys

repo = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), ".."))
doc = open(os.path.join(repo, "docs", "TCB.md"), encoding="utf-8").read()
m = re.search(r"^```tcb-files\n(.*?)^```", doc, re.S | re.M)
if not m:
    sys.exit("FAIL: docs/TCB.md has no ```tcb-files block")
entries = [l.strip() for l in m.group(1).splitlines() if l.strip() and not l.strip().startswith("#")]

files = []
for d, dirs, fs in os.walk(repo):
    dirs[:] = [x for x in dirs if not x.startswith(".") and x != "build"]
    files += [os.path.relpath(os.path.join(d, f), repo) for f in fs]

def matches(e, f):
    return f.startswith(e) and f != e.rstrip("/") if e.endswith("/") else f == e

bad = []
for e in entries:
    if not any(matches(e, f) for f in files):
        bad.append(f"entry names no file: {e}")

tests = doc.split("## Test drivers (not shipped)", 1)
drivers = set(re.findall(r"`(spec/[A-Za-z0-9_/]+\.lean)`", tests[1].split("\n## ", 1)[0])) if len(tests) > 1 else set()
must = [f for f in files if re.match(r"(spec/c/|vendor/[^/]+/c/)[^/]+\.c$", f)]
lake = open(os.path.join(repo, "spec", "lakefile.lean"), encoding="utf-8").read()
for root in re.findall(r"lean_exe\s+\w+\s+where\s+root\s*:=\s*`([\w.]+)", lake):
    must.append("spec/" + root.replace(".", "/") + ".lean")
for f in must:
    if f not in drivers and not any(matches(e, f) for e in entries):
        bad.append(f"not in the tcb-files block (and not a test driver): {f}")

if bad:
    print("FAIL:\n  " + "\n  ".join(bad)); sys.exit(1)
print(f"ok: {len(entries)} entries, {sum(any(matches(e, f) for e in entries) for f in files)} files")
