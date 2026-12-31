#!/usr/bin/env python3
"""A numbered checkout behind main must cost about what a head checkout does.

The local client once sent `workspace new --base N` to the generic planner, which
walked main again for each file. With 400 files that took over 9 s against 0.3 s.
"""
from pathlib import Path
import os, subprocess, sys, tempfile, time
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from fuzz.checked_genesis import genesis

FILES = 400
BIN = Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "spec/.lake/build/bin").resolve()
env = {k: v for k, v in os.environ.items() if not k.startswith(("MOCHI_", "MOCHID_"))}
env.update(MOCHI_AUTO_UPGRADE="0", MOCHI_CAS="0")
with tempfile.TemporaryDirectory(prefix="numbered-checkout-") as tmp:
    repo, src = Path(tmp, "repo"), Path(tmp, "src")
    repo.mkdir(); src.mkdir()
    for i in range(FILES):
        (src / f"f{i}.txt").write_text(f"file {i}\n" * 4)
    env.update(genesis(BIN / "mochi", BIN / "mochid", repo, src))

    def run(*args):
        start = time.monotonic()
        r = subprocess.run([BIN / "mochi", *args], cwd=repo, env=env, capture_output=True, text=True, timeout=120)
        assert r.returncode == 0, (args, r.stdout, r.stderr)
        return time.monotonic() - start

    run("workspace", "new", "edit", "--base", "head")
    (repo / "ws/edit/f0.txt").write_text("edited\n")
    run("land", "--agent", "a", "--intent", "edit", "edit")
    head = min(run("workspace", "new", f"head{i}", "--base", "head") for i in range(3))
    past = min(run("workspace", "new", f"past{i}", "--base", "1") for i in range(3))
    names = {f"f{i}.txt" for i in range(FILES)}
    for ws, first in (("head0", "edited\n"), ("past0", "file 0\n" * 4)):
        assert {p.name for p in (repo / "ws" / ws).glob("f*.txt")} == names, ws
        assert (repo / "ws" / ws / "f0.txt").read_text() == first, ws
    assert (repo / "ws/past0/.mochi/base").read_text().strip() == "1"
    # Generous: the defect was a factor of 30.
    assert past < 5 * head + 1, f"--base 1 took {past:.2f} s, --base head {head:.2f} s"
print(f"ok: --base 1 {past:.2f} s, --base head {head:.2f} s, {FILES} files")
