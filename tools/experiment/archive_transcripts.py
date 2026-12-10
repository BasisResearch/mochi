#!/usr/bin/env python3
"""Move a finished run's agent transcripts and scratch files where no later run's agents can read them
(E2-iso-transcripts, PREREG amendment 2026-12-10). Run as root, after the run's agents are stopped.

  archive_transcripts.py RUN_DIR...

For each run: every Claude project folder named for it (`...-e1runs-<run>-<role>`, subagents' transcripts
inside) in every agent-profile of the run's owner moves to ARCHIVE + its absolute path, and the owner's
Claude scratch folders (/tmp/claude-<uid>/*; one run at a time on the box) move to ARCHIVE/scratch/<run>.
ARCHIVE (default /root/eval-transcripts) is root's, mode 700. meter.py reads ARCHIVE's mirror of a profile's
projects folder alongside the live one, so the tokens of an archived run still count."""
import json, os, pathlib, pwd, shutil, sys

ARCHIVE = pathlib.Path(os.environ.get("EVAL_TRANSCRIPTS", "/root/eval-transcripts"))


def mirror(p):
    return ARCHIVE / pathlib.Path(p).resolve().relative_to("/")


def archive(rd):
    meta = json.load(open(rd / "run.json"))
    owner = meta.get("owner") or "evals"
    pw = pwd.getpwnam(owner)
    ARCHIVE.mkdir(mode=0o700, exist_ok=True)
    os.chmod(ARCHIVE, 0o700)
    moved = []
    for projects in pathlib.Path(pw.pw_dir).glob(".local/share/vibux/agent-profiles/claude/*/projects"):
        for d in projects.iterdir():
            if f"e1runs-{meta['run']}-" in d.name:
                dest = mirror(d)
                dest.parent.mkdir(parents=True, exist_ok=True)
                if dest.exists():            # a role resumed after an earlier archive: keep both
                    for f in d.iterdir():
                        shutil.move(str(f), str(dest / f.name))
                    d.rmdir()
                else:
                    shutil.move(str(d), str(dest))
                moved.append(str(d))
    scratch = pathlib.Path(f"/tmp/claude-{pw.pw_uid}")
    if scratch.is_dir():
        dest = ARCHIVE / "scratch" / meta["run"]
        dest.mkdir(parents=True, exist_ok=True)
        for x in scratch.iterdir():
            shutil.move(str(x), str(dest / x.name))
            moved.append(str(x))
    return {"run": meta["run"], "moved": len(moved)}


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    for a in sys.argv[1:]:
        print(json.dumps(archive(pathlib.Path(a).resolve())))
