"""A warm publication, a refused overlap and its independent cold reconstruction."""
import json
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

from flat_publish_test import BIN, ENV, cli, serving
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fuzz.checked_genesis import genesis


def durable(store):
    return tuple((store / ".mochi" / name).read_bytes() for name in ("log", "objects"))


def files(ws):
    return {str(p.relative_to(ws)): (p.read_bytes(), p.stat().st_mode & 0o111)
            for p in ws.rglob("*") if p.is_file() and ".mochi" not in p.parts}


def check(top):
    store, src, client, cold = (top / name for name in ("store", "src", "client", "cold"))
    for directory in (store, src, client, cold):
        directory.mkdir()
    (src / "clash").write_bytes(b"initial\n")
    (src / "old").write_bytes(b"rename me\n")
    (src / "stable").write_bytes(b"untouched\n")
    ENV.update(genesis(BIN / 'mochi', BIN / 'mochid', store, src))
    branches = [f"branch{i}" for i in range(6)]
    with serving(store, top / "hot.log") as url:
        for name in branches:
            cli(client, "workspace", "new", name, "--base", "1", "--remote", url)
        for index, name in enumerate(branches):
            w = client / "ws" / name
            (w / name).write_text(f"{name}\n")
            if index == 0:
                (w / "old").rename(w / "renamed")
                (w / "clash").write_bytes(b"first\n")
            if index + 1 < len(branches):
                if index:
                    cli(client, "refresh", name, "--remote", url)
                cli(client, "land", name, "--remote", url)

        # Same immutable input twice, as if the reply to the last stale writer was lost.
        (w / "clash").write_bytes(b"last\n")
        saved = top / "saved"
        shutil.copytree(w / ".mochi", saved)

        def submit(refusal=b"refused: stale"):
            p = subprocess.run([BIN / "mochi", "land", name, "--remote", url],
                               cwd=client, env=ENV, capture_output=True, timeout=90)
            assert p.returncode == 1 and refusal in p.stderr, p
            key = re.search(rb"private proposal (P-\S+)", p.stderr)[1]
            for path in ("clash", name):
                assert cli(client, "proposal", "file", key, path) == (w / path).read_bytes()
            assert (w / ".mochi/base").read_text().strip() == "1"
            return p.stderr.split(b"private proposal")[0]

        before = durable(store)
        receipt = submit()
        assert durable(store) == before
        shutil.rmtree(w / ".mochi")
        shutil.copytree(saved, w / ".mochi")
        assert submit() == receipt
        assert durable(store) == before
        out = json.loads(cli(client, "workspace", "new", "review", "--base", "head", "--json",
                             "--remote", url))
        assert not out["conflicted"] and out["base"] == len(branches), out
        review = client / "ws/review"
        assert (review / "clash").read_bytes() == b"first\n"
        assert not (review / name).exists()
        for path in ("clash", name):
            shutil.copyfile(w / path, review / path)
        submitted = top / "review-meta"
        shutil.copytree(review / ".mochi", submitted)
        landed = cli(client, "land", "review", "--remote", url)
        view = files(review)
        assert view["clash"] == (b"last\n", 0)
        assert view["stable"] == (b"untouched\n", 0)
        assert view["renamed"] == (b"rename me\n", 0) and "old" not in view
        for branch in branches:
            assert view[branch] == (f"{branch}\n".encode(), 0)
        committed = durable(store)
        assert all(new.startswith(old) and len(new) > len(old)
                   for new, old in zip(committed, before))
        # Replay a lost successful reply as well as the refused submission.
        shutil.rmtree(review / ".mochi")
        shutil.copytree(submitted, review / ".mochi")
        assert cli(client, "land", "review", "--remote", url).splitlines()[0] == landed.splitlines()[0]
        assert int((review / ".mochi/base").read_text()) == 1 + len(branches)
        # The reviewed landing created the same new path, so this old base would now
        # add a second inode there. The refusal names it, and the bytes stay private.
        assert submit(f"directory-tree conflicts: {name}.".encode()) != receipt
        assert durable(store) == committed
        table = Path(".mochi/footprint/flat-parent")
        published = (store / table).read_bytes()

    # Rebuild without any derived data. A subsequent single-head checkout must
    # reproduce all files with no append.
    (cold / ".mochi").mkdir()
    for component in ("objects", "log"):
        shutil.copyfile(store / ".mochi" / component, cold / ".mochi" / component)
    with serving(cold, top / "cold.log") as url:
        assert (cold / table).read_bytes() == published
        cli(client, "workspace", "new", "rebuilt", "--base", "head", "--remote", url)
        assert files(client / "ws/rebuilt") == view
        assert durable(cold) == committed


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="mochi-six-workspaces-") as tmp:
        check(Path(tmp))
    print("Six workspaces, retry and cold reconstruction passed.")
