"""Migrate a real historical stale-read obligation, retaining the pre-ack workspace."""
from pathlib import Path
import subprocess
import tempfile

from .checked_genesis import fixture_project, migrate_archive, TOOLS, SPEC


def histories(root, scenarios, mochi, env):
    root.mkdir()
    result = {}
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        work = Path(tmp)
        src = work / "src"
        src.mkdir()
        project = fixture_project(src)
        paths = work / "paths"
        paths.write_text("\n".join(sorted(str(p.relative_to(src)) for p in src.rglob("*") if p.is_file())))
        for name in ("fresh", "replay", "collision"):
            (work / name).mkdir()
        subprocess.run(["lake", "env", "lean", "--run", TOOLS / "resolve_reply_effect_test.lean",
                        src, paths, work], cwd=SPEC, env=env, check=True)
        for name in scenarios:
            store = root / name
            store.mkdir()
            stage = root / (name + "-publication")
            stage.mkdir()
            result[name] = migrate_archive(work / name, stage / "stage", project, store)
            subprocess.run([mochi, "workspace", "new", "worker", "--base", "4"],
                           env={**env, **result[name]}, cwd=store, check=True)
            meta = store / "ws/worker/.mochi"
            (meta / "reads").write_text("a\n")
            (meta / "modes").unlink(missing_ok=True)
    return result
