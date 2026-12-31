#!/usr/bin/env python3
"""A store with no `spec/pinned` lands on the one checked path without a statement check.
Once main has the file the check applies, and no landing can remove it."""
import argparse
from pathlib import Path
import os, shutil, subprocess, sys, tempfile
TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))
from fuzz.checked_genesis import fixture_project, genesis, migrate_archive, serving

ap = argparse.ArgumentParser()
for name in ("mochi", "mochid"):
    ap.add_argument("--" + name, required=True, type=lambda p: Path(p).resolve(strict=True))
a = ap.parse_args()
clean = {k: v for k, v in os.environ.items() if not k.startswith(("MOCHI_", "MOCHID_"))}
clean.update(MOCHI_AUTO_UPGRADE="0", MOCHI_CAS="0")

with tempfile.TemporaryDirectory(prefix="no-policy-") as tmp:
    tmp = Path(tmp)
    for arm in ("local", "remote"):
        repo, src, client = (tmp / arm / x for x in ("repo", "src", "client"))
        for d in (repo, src, client):
            d.mkdir(parents=True)
        (src / "a.txt").write_text("one\n")
        (src / "run.sh").write_text("echo hi\n")
        env = dict(clean, **genesis(a.mochi, a.mochid, repo, src, policy=False))
        cwd = repo if arm == "local" else client
        url = []

        def run(*args, ok=True):
            r = subprocess.run([a.mochi, *args, *url], cwd=cwd, env=env, capture_output=True, text=True, timeout=150)
            assert (r.returncode == 0) == ok, (arm, args, r.stdout, r.stderr)
            return r.stdout + r.stderr

        def wal():
            return [(repo / ".mochi" / f).read_bytes() for f in ("objects", "log")]

        def edit(ws, change, ok=True):
            run("workspace", "new", ws, "--base", "head")
            change(cwd / "ws" / ws)
            before = wal()
            out = run("land", "--agent", "t", "--intent", ws, ws, ok=ok)
            assert (wal() == before) != ok, (arm, ws, "a refusal must write nothing", out)
            return out

        def plain(w):
            (w / "a.txt").write_text("two\n")
            (w / "run.sh").chmod(0o755)

        def lean(w):
            (w / "spec").mkdir()
            (w / "spec/Loose.lean").write_text("theorem t : 1 = 1 := rfl\n")

        def session():
            edit("plain", plain)
            edit("lean", lean)
            edit("reword", lambda w: (w / "spec/Loose.lean").write_text("theorem t : 2 = 2 := rfl\n"))
            # A stale edit is refused here as in any other store.
            for n in ("x", "y"):
                run("workspace", "new", n, "--base", "head")
                (cwd / "ws" / n / "a.txt").write_text(n + "\n")
            run("land", "--agent", "t", "--intent", "x", "x")
            before = wal()
            run("land", "--agent", "t", "--intent", "y", "y", ok=False)
            assert wal() == before
            edit("adopt", lambda w: ((w / "spec/Loose.lean").unlink(), fixture_project(w)))
            edit("docs", lambda w: (w / "a.txt").write_text("three\n"))
            assert "statement check" in edit("unchecked", lambda w: (w / "spec/Mochi/Basic.lean").write_text(
                "theorem keep (n : Nat) : n = n := rfl\ntheorem more : 1 = 1 := rfl\n"), ok=False)
            edit("remove", lambda w: (w / "spec/pinned").unlink(), ok=False)

        # The statement check has one time limit and no default, so no writer opens without it.
        if arm == "local":
            run("workspace", "new", "unset", "--base", "head")
            (cwd / "ws/unset/a.txt").write_text("unset\n")
        for value in (None, "0", "soon"):
            bad = {k: v for k, v in env.items() if k != "MOCHI_PUBLICATION_TIMEOUT_MS"}
            if value is not None:
                bad["MOCHI_PUBLICATION_TIMEOUT_MS"] = value
            before = wal()
            r = subprocess.run([a.mochid, "serve", "--port", "0"] if arm == "remote" else
                               [a.mochi, "land", "--agent", "t", "--intent", "unset", "unset"],
                               cwd=repo, env=bad, capture_output=True, text=True, timeout=30)
            assert r.returncode and "MOCHI_PUBLICATION_TIMEOUT_MS" in r.stdout + r.stderr, (arm, value, r)
            assert wal() == before

        if arm == "local":
            session()
            # Binding again, now with a policy, gives the store a baseline to check against.
            tree = tmp / "tree"
            shutil.copytree(repo / "ws/docs/spec", tree, ignore=shutil.ignore_patterns(".lake", ".mochi"))
            head = (repo / "ws/docs/.mochi/base").read_text().strip()
            again = tmp / "again"
            again.mkdir()
            shutil.copytree(repo / ".mochi", again / "old/.mochi")
            checker = TOOLS / "publication_check.py"
            cmd = [sys.executable, "-B", TOOLS / "migrate_publication.py", again / "old", again / "stage", "--checker", checker]
            r = subprocess.run(cmd, capture_output=True, text=True, env=clean)
            assert r.returncode and "give its trusted baseline" in r.stderr, r.stderr
            subprocess.run([*cmd, "--baseline", tree, "--baseline-change", head], check=True, env=clean)
            shutil.rmtree(repo / ".mochi")
            (again / "stage/active/.mochi").rename(repo / ".mochi")
            env.update(MOCHI_PUBLICATION_SEED=str(again / "stage/seed"), MOCHI_STATEMENTS_DIR=str(again / "stage/checks"))
            edit("checked", lambda w: (w / "spec/Mochi/Basic.lean").write_text(
                "theorem keep (n : Nat) : n = n := rfl\ntheorem more : 1 = 1 := rfl\n"))
            edit("broken", lambda w: (w / "spec/Mochi/Basic.lean").write_text(
                "theorem keep (n : Nat) : n + 0 = n := rfl\n"), ok=False)
        else:
            with serving(a.mochid, repo, env) as u:
                url[:] = ["--remote", u]
                session()
        print("ok:", arm, flush=True)
