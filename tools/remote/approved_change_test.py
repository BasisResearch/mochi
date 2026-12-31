#!/usr/bin/env python3
"""A migrated store honours an approval in `spec/pinned` with no second migration.

An approval counts for the landing that adds its line, and only for the name (or the exact
new meaning) it gives. Every other change of a statement or a meaning is refused."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json, os, subprocess, sys, tempfile
from pathlib import Path
TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))
from fuzz.checked_genesis import fixture_project, genesis, serving

ap = argparse.ArgumentParser()
for name in ("mochi", "mochid"):
    ap.add_argument("--" + name, required=True, type=lambda p: Path(p).resolve(strict=True))
a = ap.parse_args()
clean = {k: v for k, v in os.environ.items() if not k.startswith(("MOCHI_", "MOCHID_"))}
clean.update(MOCHI_AUTO_UPGRADE="0", MOCHI_CAS="0", LEAN_NUM_THREADS="2")


def text(keep="n = n", d="n + 1", gone=True):
    return (f"def d (n : Nat) : Nat := {d}\n"
            f"theorem keep (n : Nat) : {keep} := by simp\n"
            "theorem uses : d 1 = d 1 := rfl\n" + ("theorem gone : 1 = 1 := rfl\n" if gone else ""))


def arm(tmp, kind):
    repo, src, client = (tmp / kind / x for x in ("repo", "src", "client"))
    for p in (repo, src, client):
        p.mkdir(parents=True)
    (fixture_project(src) / "Mochi/Basic.lean").write_text(text())
    (src / "spec/pinned").write_text("approve keep\n")      # an approval from before the migration
    env = dict(clean, **genesis(a.mochi, a.mochid, repo, src))
    seed = Path(env["MOCHI_PUBLICATION_SEED"]) / "seal.json"
    sealed = seed.read_bytes()
    cwd, url, count = (repo if kind == "local" else client), [], [0]

    def run(*args, ok=True):
        r = subprocess.run([a.mochi, *args, *url], cwd=cwd, env=env, capture_output=True, text=True, timeout=150)
        assert (r.returncode == 0) == ok, (kind, args, r.stdout, r.stderr)
        return r.stdout + r.stderr

    def wal():
        return [(repo / ".mochi" / f).read_bytes() for f in ("objects", "log")]

    def land(why, body=None, approve=(), ok=True):
        count[0] += 1
        ws = f"w{count[0]}"
        run("workspace", "new", ws, "--base", "head")
        spec = cwd / "ws" / ws / "spec"
        if body is not None:
            (spec / "Mochi/Basic.lean").write_text(body)
        with (spec / "pinned").open("a") as f:
            f.writelines(line + "\n" for line in approve)
        before = wal()
        out = run("land", "--agent", "t", "--intent", why, ws, ok=ok)
        assert (wal() != before) == ok, (kind, why, out)
        assert ok or "statement check" in out, (kind, why, out)
        return spec

    def session():
        A, B = "n + 0 = n", "0 + n = n"
        land("no approval in this landing", text(A), ok=False)
        land("another name", text(A), ["approve gone"], ok=False)
        land("an approved statement", text(A), ["approve keep"])
        land("a spent approval", text(B), ok=False)
        land("approved again", text(B), ["approve keep"])
        land("an approval on its own", approve=["approve gone"])
        land("the change after its approval", text(B, gone=False), ok=False)
        land("an approved deletion", text(B, gone=False), ["approve gone"])

        moved = text(B, d="n + 2", gone=False)
        land("a meaning", moved, ok=False)
        land("a meaning by name only", moved, ["approve d", "approve uses"], ok=False)
        land("a wrong fingerprint", moved, ["approve-meaning d 123"], ok=False)
        # The local tool applies the same rule and prints the line to write.
        old, new = (tmp / kind / x for x in ("old", "new"))
        for tree, body in ((old, text(B, gone=False)), (new, moved)):
            (fixture_project(tree) if tree.mkdir() is None else tree).joinpath("Mochi/Basic.lean").write_text(body)

        def compare():
            r = subprocess.run(["bash", TOOLS / "spec_statements.sh", old / "spec", new / "spec",
                                TOOLS.parent / "spec/.lake/build/bin/leanfacts"],
                               env=clean, capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
            return json.loads(r.stdout)
        got = compare()
        assert got["meaning_changed"] == ["uses"] and got["meaning_approved"] == [], got
        line = "approve-meaning d " + got["meaning_cause_fingerprints"]["d"]
        (new / "spec/pinned").write_text(line + "\n")
        got = compare()
        assert got["meaning_changed"] == [] and got["meaning_approved"] == ["uses"], got
        (old / "spec/pinned").write_text(line + "\n")
        assert compare()["meaning_changed"] == ["uses"], "the local tool took a spent approval"

        land("an approved meaning", moved, [line])
        land("the next meaning", text(B, d="n + 3", gone=False), ok=False)
        land("the old meaning", text(B, gone=False), ok=False)
        spec = land("a new theorem", moved + "theorem more : 2 = 2 := rfl\n")
        assert seed.read_bytes() == sealed, "the store was bound again"
        assert (spec / "pinned").read_text().count("approve keep\n") == 3

    if kind == "local":
        session()
    else:
        with serving(a.mochid, repo, env) as u:
            url[:] = ["--remote", u]
            session()
    return kind


with tempfile.TemporaryDirectory(prefix="approved-change-") as tmp, ThreadPoolExecutor(2) as pool:
    for done in pool.map(lambda k: arm(Path(tmp), k), ("local", "remote")):
        print("ok:", done, flush=True)
