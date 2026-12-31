#!/usr/bin/env python3
"""Build a small archive in a test directory. Run the real offline migration."""
import argparse
import contextlib
import os
from pathlib import Path
import shlex
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import uuid

TOOLS = Path(__file__).resolve().parents[1]
SPEC = TOOLS.parent / "spec"


def fixture_project(tree):
    project = tree / "spec"
    if any(p.is_symlink() and (p == project or project in p.parents) for p in tree.rglob("*")):
        raise ValueError("linked Lean inputs")
    if not (project / "lakefile.lean").exists() and not (project / "lakefile.toml").exists():
        project.mkdir(exist_ok=True)
        if any((project / name).exists() for name in ("Mochi", "Mochi.lean", "pinned", "lean-toolchain", "lake-manifest.json")):
            raise ValueError("incomplete Lean fixture")
        (project / "Mochi").mkdir(parents=True)
        (project / "Mochi/Basic.lean").write_text("theorem keep (n : Nat) : n = n := rfl\n")
        (project / "Mochi.lean").write_text("import Mochi.Basic\n")
        (project / "pinned").write_text("")
        (project / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage fixture\nlean_lib Mochi\n")
        shutil.copyfile(SPEC / "lean-toolchain", project / "lean-toolchain")
        (project / "lake-manifest.json").write_text(
            (SPEC / "lake-manifest.json").read_text().replace('"mochi"', '"fixture"'))
    return project


def genesis(mochi, mochid, store, source, stale=None, policy=True):
    """A checked store holding `source` as change 1. Without `policy`, one with no `spec/pinned`.

    `stale=(left, right, read)` archives the only open item a migration can carry over: the
    edits `left` (change 2) and `right` (change 3) of existing files, both made on change 1,
    where `right` read a file `left` wrote, merged as change 4. L3 is then open and stale.
    """
    for binary, name in [(mochi, "mochi"), (mochid, "mochid")]:
        if not Path(binary).samefile(SPEC / ".lake/build/bin" / name):
            raise ValueError(f"fixture and {name} must use the same build")
    source, store = Path(source).resolve(strict=True), Path(store).absolute()
    if not source.is_dir() or store.is_relative_to(source) or store.is_symlink():
        raise ValueError("use separate source and empty store directories")
    store.mkdir(parents=True, exist_ok=True)
    if os.path.lexists(store / ".mochi"):
        raise ValueError("fixture store already initialized")
    root = Path(tempfile.mkdtemp(prefix="publication-", dir=store.parent))
    stage = root / "stage"
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        archive = Path(tmp) / "archive"
        archive.mkdir()
        tree = Path(tmp) / "source"
        shutil.copytree(source, tree, symlinks=True, ignore=shutil.ignore_patterns(".lake", ".mochi"))
        project = fixture_project(tree) if policy else None
        paths = Path(tmp) / "paths"
        rows = []
        for p in sorted(tree.rglob("*")):
            if p.is_symlink():
                link = os.readlink(os.fsencode(p))
                p.unlink()
                p.write_bytes(link)
                mode = "l"
            elif p.is_file():
                mode = "x" if p.stat().st_mode & 0o111 else "f"
            else:
                continue
            rows.append(mode + str(p.relative_to(tree)))
        paths.write_text("\n".join(rows))
        extra = []
        if stale:
            left, right, read = stale
            for side, edits in dict(left=left, right=right, both={**left, **right}).items():
                shutil.copytree(tree, Path(tmp) / side)
                for name, data in edits.items():
                    if not (tree / name).is_relative_to(tree) or ".." in Path(name).parts or not (tree / name).is_file():
                        raise ValueError("an archived edit must change an existing file")
                    (Path(tmp) / side / name).write_bytes(data)
                extra.append(Path(tmp) / side)
            extra.append(read)
        subprocess.run(["lake", "env", "lean", "--run", Path(__file__).with_name("CheckedGenesis.lean"),
                        tree, archive, paths, *extra], cwd=SPEC, check=True)
        return migrate_archive(archive, stage, project, store)


def migrate_archive(archive, stage, project, store):
    checker = TOOLS / "publication_check.py"
    baseline = ["--baseline", project, "--baseline-change", "1"] if project else []
    subprocess.run([sys.executable, "-B", TOOLS / "migrate_publication.py", archive, stage,
                    *baseline, "--checker", checker], check=True)
    (stage / "active/.mochi").rename(store / ".mochi")
    return dict(MOCHI_CHECKER_ROOT=str(TOOLS.parent), MOCHI_PUBLICATION_CHECKER=str(checker),
                MOCHI_PUBLICATION_SEED=str(stage / "seed"), MOCHI_STATEMENTS_DIR=str(stage / "checks"),
                MOCHI_PROPOSALS=str(stage.parent / "private"),
                MOCHI_PUBLICATION_TIMEOUT_MS="120000")


@contextlib.contextmanager
def serving(mochid, store, env):
    """A private loopback daemon on `store`, for a fixture too large to land on locally."""
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    with tempfile.TemporaryFile("w+") as log:
        daemon = subprocess.Popen([mochid, "serve", "--port", str(port)], cwd=store, env=env,
                                  stdout=log, stderr=log)
        try:
            for _ in range(1200):
                text = os.pread(log.fileno(), 1 << 20, 0)
                if b"ready on" in text:
                    break
                if daemon.poll() is not None:
                    raise RuntimeError(text.decode(errors="replace"))
                time.sleep(.05)
            else:
                raise RuntimeError("fixture daemon not ready")
            yield f"http://127.0.0.1:{port}"
        finally:
            daemon.terminate()
            daemon.wait(timeout=30)


def commit_file(mochi, store, env, name, data, url=None):
    """Extend a test store through an ordinary checked, single-parent edit."""
    remote = ["--remote", url] if url else []
    workspace = "fixture-" + uuid.uuid4().hex
    def run(*args):
        subprocess.run([mochi, *args, *remote], cwd=store, env=env, check=True,
                       stdout=subprocess.DEVNULL, timeout=120)
    run("workspace", "new", workspace, "--base", "head")
    path = store / "ws" / workspace / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    run("land", "--agent", "fixture", "--intent", "fixture edit", workspace)
    run("workspace", "rm", workspace)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("mochi", "mochid", "store", "source", "env"):
        parser.add_argument("--" + key, required=True, type=Path)
    args = parser.parse_args()
    env = genesis(args.mochi, args.mochid, args.store, args.source)
    with args.env.open("x") as stream:
        for key, value in env.items():
            print(f"export {key}={shlex.quote(value)}", file=stream)
