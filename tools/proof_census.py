"""Run from spec with lake env python3 ../tools/proof_census.py > census.csv.

Build imports first. Run only on trusted code, including its #eval commands.
Counts include startup, imports and the final probe. kheartbeats is the raw
IO.getNumHeartbeats counter divided by 1000, as for Lean's maxHeartbeats."""
import argparse
import concurrent.futures
import csv
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

# Approximate written proof size. Exclude statements, comments and blank lines.
DECL = re.compile(r"^[ \t]*(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|public)\s+)*(theorem|lemma|example|def|abbrev|instance|structure|inductive|opaque|class|namespace|section|end|open|set_option|attribute|variable|syntax|macro|initialize|#\w+)\b", re.M)


def sizes(source):
    code = re.sub(r"/-.*?-\/|--[^\n]*", "", source, flags=re.S)
    starts = list(DECL.finditer(code))
    bodies = []
    for i, m in enumerate(starts):
        if m[1] not in ("theorem", "lemma", "example"):
            continue
        chunk = code[m.end():starts[i+1].start() if i+1 < len(starts) else None]
        body = re.split(r":=| where\b|^\s*\|", chunk, maxsplit=1, flags=re.M)[-1]
        bodies.append(body)
    return len(source.splitlines()), len(bodies), sum(
        bool(line.strip()) for body in bodies for line in body.splitlines()
    )


def measure(path):
    if path.is_absolute() or ".." in path.parts:
        raise ValueError("Use a relative module path under spec/")
    source = path.read_text()
    counts = sizes(source)
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / path
        copy.parent.mkdir(parents=True, exist_ok=True)
        copy.write_text(source + '\n#eval (do IO.println s!"CENSUS {(← IO.getNumHeartbeats)}" : IO Unit)\n')
        with tempfile.TemporaryFile() as log:
            start = time.monotonic()
            with subprocess.Popen(["lean", "-R", tmp, "-j1", "-DElab.async=false", str(copy)],
                                  stdout=log, stderr=subprocess.STDOUT) as p:
                _, status, usage = os.wait4(p.pid, 0)
                p.returncode = os.waitstatus_to_exitcode(status)
            elapsed = time.monotonic() - start
            log.seek(0)
            output = log.read().decode(errors="replace")
    match = re.search(r"^CENSUS (\d+)$", output, re.M)
    if p.returncode or not match:
        print(path, next((s for s in output.splitlines() if "error" in s), output[-200:]), file=sys.stderr)
        return [path, *counts, "", "", ""]
    return [path, *counts, round(elapsed, 3), round(usage.ru_utime, 3), int(match[1]) // 1000]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=2)
    parser.add_argument("files", type=Path, nargs="*")
    args = parser.parse_args()
    paths = args.files or sorted(
        path for path in Path(".").rglob("*.lean")
        if not str(path).startswith(".") and path.name != "lakefile.lean"
    )
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["module", "lines", "proofs", "proof_lines", "wall_s", "user_s", "kheartbeats"])
    failed = False
    with concurrent.futures.ThreadPoolExecutor(args.j) as pool:
        for row in pool.map(measure, paths):
            writer.writerow(row)
            sys.stdout.flush()
            failed |= row[-1] == ""
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
