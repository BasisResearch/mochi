#!/usr/bin/env python3
"""Compare complete local/daemon results, excluding caches and event timestamps."""
import argparse
import hashlib
import json
from pathlib import Path
import stat


def state(path):
    store = path / "store"
    ws = {}
    for p in sorted((store / "ws").rglob("*")):
        if p.is_file() and p.name not in ("status-cache", "status-basis"):
            ws[str(p.relative_to(store / "ws"))] = (
                hashlib.sha256(p.read_bytes()).hexdigest(), stat.S_IMODE(p.stat().st_mode))
    events = []
    p = store / ".mochi/events.jsonl"
    if p.exists():
        for line in p.read_text().splitlines():
            if line:
                event = json.loads(line)
                event.pop("ts", None)
                events.append(event)
    result = json.loads((path / "result.json").read_text())
    assert not result["capped"], f"incomplete operation: {path}"
    return dict(command=result["command"], inputs=result["input_sha256"],
                exit=result["exit"], stdout=(path / "stdout").read_bytes(),
                stderr=(path / "stderr").read_bytes(), workspace=ws, events=events,
                canonical={n: hashlib.sha256((store / ".mochi" / n).read_bytes()).hexdigest()
                           for n in ("objects", "log")})


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("left", type=Path)
    ap.add_argument("right", type=Path)
    args = ap.parse_args()
    a, b = state(args.left), state(args.right)
    bad = [key for key in a if a[key] != b[key]]
    print("mismatches", len(bad))
    if bad:
        print("differing:", ", ".join(bad))
        raise SystemExit(1)


if __name__ == "__main__":
    main()
