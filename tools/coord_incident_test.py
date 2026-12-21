#!/usr/bin/env python3
"""Replay GLM-5.4 W1-s00 2C against a private copy of the archived store.
No data from the pilot is written back. Pass the directory containing .mochi.
"""
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import statistics
import subprocess
import tempfile
import time
from coordination_test import BIN, ENV

CHECK = {
    "objects": "a9e11fbd4d6aa16c18be6d27b3e89f240cf23dbcf986d87e0923bb675cef5943",
    "log": "ead27d285c220f371305000a586d79c765ed37486536a83ea02d6d1d44871794",
    "events.jsonl": "bb46dc9a34f6eae3e8f02f79c6574c5f447baa1984106704db1db5b5610da4c6",
}
IDS = ["F467", "F2004", "F4006"]


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("--before", type=Path, required=True)
    p.add_argument("--mochi", type=Path, default=BIN / "mochi")
    p.add_argument("--pairs", type=int, default=7)
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="mochi-w1-2c-") as tmp:
        root = Path(tmp)
        store = root / ".mochi"
        store.mkdir()
        for filename, sha in CHECK.items():
            saved = args.archive / ".mochi" / filename
            assert digest(saved) == sha, filename
            shutil.copyfile(saved, store / filename)
        def invoke(m, *argv, rc=0):
            start = time.monotonic()
            c = subprocess.run([m, *argv, "--json"], cwd=root, env=ENV, text=True,
                               capture_output=True, timeout=60)
            ms = round((time.monotonic() - start)*1000, 2)
            assert c.returncode == rc, (c.returncode, c.stderr, c.stdout[:450])
            return json.loads(c.stdout), ms
        # Immutable original landing. The later scratch edits are unavailable.
        invoke(args.mochi, "workspace", "new", "a3", "--base", "5", "--adopt")
        (root / "ws/a3/uncommitted").write_text("preserve this scratch file\n")
        def stamp():
            files = [store / f for f in CHECK]
            files.extend(f for f in (root / "ws").rglob("*") if f.is_file())
            return {f: digest(f) for f in files}
        initial = stamp()
        samples = {"before": [], "after": [], "list": [], "status": []}
        for k in range(args.pairs):
            for prior in ((True, False) if k % 2 == 0 else (False, True)):
                m = args.before if prior else args.mochi
                r, ms = invoke(m, "resolve", *IDS, "L3", "L5", "--workspace", "a3", rc=1 if prior else 5)
                samples["before" if prior else "after"].append(ms)
                if prior:
                    assert "unknown conflict F467" in r["error"], r
                    _, cost = invoke(m, "conflicts")
                    samples["list"].append(cost)
                else:
                    assert r["status"] == "already_resolved" and r["resolved_by"] == 7
                    assert r["remaining"] == [] and r["original_changes"] == [5]
                    assert not r["committed"] and not r["wrote"] and not r["removed"]
                    assert not r["ok"] and len(r["reconciliation"]) >= 3
                    assert any(row["status"] == "uncertain" and row["delta"] for row in r["reconciliation"])
                    seen, cost = invoke(m, "conflict", "status", *IDS, "--workspace", "a3", rc=5)
                    assert seen["resolutions"] == dict.fromkeys(IDS, 7)
                    samples["status"].append(cost)
                assert initial == stamp(), "resolve retry mutated the store or workspace"
        samples["before_with_list"] = [a+b for a,b in zip(samples["before"],samples["list"])]
        print(json.dumps({"samples_ms":samples,
                          "median_ms":{k:statistics.median(v) for k,v in samples.items()}}))


if __name__ == "__main__":
    main()
