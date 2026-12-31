#!/usr/bin/env python3
"""Empty-store mirror admission, with export stubbed and Git never executed."""
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis

ROOT = Path(__file__).resolve().parents[2]
M = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "spec/.lake/build/bin/mochi"
SCRIPT = ROOT / "tools/site/mochid/mochi-github-sync"
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
for name in ("MOCHI_REMOTE", "MOCHI_TOKEN", "MOCHI_AUTO_UPGRADE", "MOCHI_UPGRADED",
             "MOCHI_MAPPED", "MOCHI_FOOTPRINT", "KEEPMODES_ONLY", "SHRINK_ONLY"):
    ENV.pop(name, None)

with tempfile.TemporaryDirectory(prefix="mochi-mirror-empty-") as tmp:
    root = Path(tmp)
    bins = root / "bin"
    bins.mkdir()
    (bins / "mochi").symlink_to(M)
    marker = root / "export-called"
    export = bins / "mogi"
    export.write_text("#!/bin/sh\nprintf called >> " + shlex.quote(str(marker)) + "\nexit 23\n")
    export.chmod(0o755)
    forbidden = root / "git-called"
    git = bins / "git"
    git.write_text("#!/bin/sh\nprintf forbidden >> " + shlex.quote(str(forbidden)) + "\nexit 99\n")
    git.chmod(0o755)
    env_file = root / "env.sh"
    env_file.write_text("BIN=" + shlex.quote(str(bins)) + "\n"
                        "project() { NAME=fixture; REPO=local; MIRROR=unused; BRANCH=main; }\n"
                        'snapshot() { cp -R "$STORE/.mochi" "$1/.mochi"; }\n')
    env = dict(ENV, MOCHI_ENV=str(env_file), PATH=str(bins) + os.pathsep + ENV["PATH"])
    for populated in (False, True):
        store = root / ("populated" if populated else "empty")
        store.mkdir()
        if populated:
            src = root / "src"
            src.mkdir()
            (src / "a.txt").write_text("content\n")
            env.update(genesis(M, M.with_name("mochid"), store, src))
        else:
            subprocess.run([M, "init"], cwd=store, env=ENV, check=True, capture_output=True)
        r = subprocess.run(["sh", str(SCRIPT), "fixture"], env=dict(env, STORE=str(store)),
                           capture_output=True, timeout=10)
        assert not forbidden.exists(), "Git was invoked"
        if populated:
            assert marker.exists(), "nonempty store skipped export"
            assert b"has no changes" not in r.stderr, r.stderr
        else:
            assert r.returncode == 0 and b"has no changes" in r.stderr, (r.returncode, r.stderr)
            assert not marker.exists(), "empty store attempted export"
print("PASS mirror empty-store admission: empty skips export; nonempty reaches export stub; no Git")
