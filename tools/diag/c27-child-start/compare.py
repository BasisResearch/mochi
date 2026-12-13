#!/usr/bin/env python3
"""Compare two successful production-copy land probes; no network access."""
import argparse
import filecmp
import json
from pathlib import Path
import re
from urllib.parse import urlsplit


def events(root):
    rows = [json.loads(line) for line in (root / "store/.mochi/events.jsonl").read_text().splitlines() if line]
    return [{key: value for key, value in row.items() if key != "ts"} for row in rows]


def workspace(root):
    base = root / "clients/ws/probe"
    if not base.is_dir():
        raise ValueError("missing probe workspace: " + str(base))
    return {p.relative_to(base).as_posix(): p for p in base.rglob("*")
            if p.is_file() and not {".mochi", ".lake", ".git"}.intersection(p.relative_to(base).parts)}


def metadata(root, result):
    base = root / "clients/ws/probe/.mochi"
    if not (base / "base").is_file():
        raise ValueError("missing workspace base")
    origin = urlsplit((base / "remote").read_text().strip())
    ready = re.search(r"ready on ([^ ]+)", result["ready_log"])
    if not ready or origin.scheme != "http" or origin.netloc != ready[1] or origin.path or origin.query or origin.fragment:
        raise ValueError("workspace remote does not name its test daemon")
    return {p.relative_to(base).as_posix(): p for p in base.rglob("*")
            if p.is_file() and p != base / "remote"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--json", dest="json_out", type=Path)
    args = parser.parse_args()
    before, after = args.baseline, args.candidate
    results = [json.loads((p / "result.json").read_text()) for p in (before, after)]
    for result in results:
        if [r["label"] for r in result["commands"]] != ["workspace", "probe"] or any(
                r["returncode"] != 0 for r in result["commands"]):
            raise ValueError("comparison requires successful workspace creation and landing")
    if results[0]["before"] != results[1]["before"]:
        raise ValueError("probes started from different stores")
    checks = {name: filecmp.cmp(before / "store/.mochi" / name,
                                after / "store/.mochi" / name, shallow=False)
              for name in ("objects", "log")}
    checks.update({name: filecmp.cmp(before / name, after / name, shallow=False)
                   for name in ("workspace.log", "probe.log")})
    checks["ordered_events_except_ts"] = events(before) == events(after)
    left, right = workspace(before), workspace(after)
    checks["workspace_paths"] = left.keys() == right.keys()
    different = sorted(name for name in left.keys() & right.keys()
                       if not filecmp.cmp(left[name], right[name], shallow=False))
    checks["workspace_bytes"] = not different
    left_meta, right_meta = [metadata(p, r) for p, r in zip((before, after), results)]
    checks["workspace_state_metadata"] = left_meta.keys() == right_meta.keys() and all(
        filecmp.cmp(left_meta[name], right_meta[name], shallow=False) for name in left_meta)
    result = {"checks": checks, "workspace_file_count": len(left),
              "workspace_metadata_file_count": len(left_meta),
              "different_workspace_files": different,
              "mismatches": sum(not value for value in checks.values())}
    output = json.dumps(result, indent=2) + "\n"
    if args.json_out:
        args.json_out.write_text(output)
    else:
        print(output, end="")
    print("mismatches", result["mismatches"])
    return int(result["mismatches"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
