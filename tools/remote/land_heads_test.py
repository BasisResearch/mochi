"""A warm publication, a conflicted merge and its independent cold reconstruction."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from flat_publish_test import BIN, ENV, cli, serving


def durable(store):
    return tuple((store / ".mochi" / name).read_bytes() for name in ("log", "objects"))


def files(ws):
    return {p.name: (p.read_bytes(), p.stat().st_mode & 0o111)
            for p in ws.iterdir() if p.name != ".mochi"}


def check(top):
    store, src, client, cold = (top / name for name in ("store", "src", "client", "cold"))
    for directory in (store, src, client, cold):
        directory.mkdir()
    (src / "clash").write_bytes(b"initial\n")
    (src / "old").write_bytes(b"rename me\n")
    (src / "stable").write_bytes(b"untouched\n")
    cli(store, "init")
    cli(store, "snapshot", "--agent", "seed", str(src))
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
                cli(client, "land", name, "--remote", url)

        # Same immutable input twice, as if the reply to the last stale writer was lost.
        (w / "clash").write_bytes(b"last\n")
        saved = top / "saved"
        shutil.copytree(w / ".mochi", saved)

        def submit():
            p = subprocess.run([BIN / "mochi", "land", "--json", name, "--remote", url],
                               cwd=client, env=ENV, capture_output=True, timeout=90)
            assert p.returncode == 3, (p.returncode, p.stdout, p.stderr)
            response = json.loads(p.stdout)
            assert response["committed"] and response["conflicts"] == ["clash"], response
            assert response["change"] == 1 + len(branches)
            return p.stdout

        receipt = submit()
        before = durable(store)
        shutil.rmtree(w / ".mochi")
        shutil.copytree(saved, w / ".mochi")
        assert submit() == receipt
        assert durable(store) == before
        out = json.loads(cli(client, "workspace", "new", "merged", "--base", "head", "--json",
                             "--remote", url))
        assert out["conflicted"] == ["clash"], out
        assert out["base"] == 2 + len(branches), out
        view = files(client / "ws/merged")
        assert view["stable"] == (b"untouched\n", 0)
        assert view["renamed"] == (b"rename me\n", 0) and "old" not in view
        for branch in branches:
            assert view[branch] == (f"{branch}\n".encode(), 0)
        committed = durable(store)
        assert all(new.startswith(old) and len(new) > len(old)
                   for new, old in zip(committed, before))
        # Replay the same lost reply again after the frontier advanced. The
        # report belongs to the original prefix and must not append a second time.
        shutil.rmtree(w / ".mochi")
        shutil.copytree(saved, w / ".mochi")
        assert submit() == receipt
        assert durable(store) == committed
        assert int((w / ".mochi/base").read_text()) == 1 + len(branches)
        table = Path(".mochi/footprint/flat-parent")
        published = (store / table).read_bytes()

    # Rebuild without any derived data. A subsequent single-head checkout must
    # reproduce all files (including the conflict presentation) with no append.
    (cold / ".mochi").mkdir()
    for component in ("objects", "log"):
        shutil.copyfile(store / ".mochi" / component, cold / ".mochi" / component)
    with serving(cold, top / "cold.log") as url:
        assert (cold / table).read_bytes() == published
        cli(client, "workspace", "new", "rebuilt", "--base", "head", "--remote", url)
        assert files(client / "ws/rebuilt") == view
        assert durable(cold) == committed


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="mochi-six-heads-") as tmp:
        check(Path(tmp))
    print("Six-head merge, retry and cold reconstruction passed.")
