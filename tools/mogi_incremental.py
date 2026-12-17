#!/usr/bin/env python3
"""Append a first-parent Git range to an existing, offline Mochi store.

Uses ordinary workspace/land commands, including their mode batch and WAL.
Never writes objects/log directly, refreshes, rebases, or pushes. It starts
only its own private loopback daemon; production services are never contacted
or stopped/restarted.
A private authenticated daemon holds the store lock through the entire import.
The exact initial log is checked before startup and again under its lifetime lock.
Each completed commit is independently checked out and compared with git archive.
See docs/git-incremental-import.md for the pinned Cove command and recovery.
"""

import argparse
import dataclasses
import hashlib
import fcntl
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import secrets
import socket
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import uuid


class Refused(RuntimeError):
    pass


class TreeMismatch(Refused):
    def __init__(self, message, count):
        super().__init__(message)
        self.count = count


@dataclasses.dataclass(frozen=True)
class Entry:
    mode: str
    data: bytes


def run(argv, *, cwd=None, env=None):
    proc = subprocess.run(argv, cwd=cwd, env=env, capture_output=True)
    if proc.returncode:
        raise Refused(f"{Path(argv[0]).name} failed ({proc.returncode}): "
                      f"{proc.stderr.decode(errors='replace').strip()} "
                      f"{proc.stdout.decode(errors='replace')[:1000].strip()}")
    return proc.stdout


def git(repo, *args):
    return run(["git", "-C", str(repo), *args])


def commit_id(repo, rev):
    return git(repo, "rev-parse", "--verify", "--end-of-options",
               rev + "^{commit}").decode("ascii").strip()


def path_name(name):
    parts = PurePosixPath(name).parts
    if (not parts or name.startswith("/") or str(PurePosixPath(name)) != name
            or any(p in ("..", ".mochi", ".git", ".lake", "__pycache__") for p in parts)
            or any(c in name for c in "\x00\n\r\t")):
        raise Refused(f"path cannot be represented by a Mochi workspace: {name!r}")
    try:
        name.encode("utf-8", "strict")
    except UnicodeError as exc:
        raise Refused(f"path is not UTF-8: {name!r}") from exc
    return name


def archive(repo, commit):
    # Reject submodules: archive would otherwise silently omit their content.
    listing = git(repo, "ls-tree", "-r", "-z", commit)
    for row in listing.split(b"\0"):
        if row and row.split(b" ", 1)[0] == b"160000":
            raise Refused(f"Git submodule cannot be imported: {row!r}")
    result = {}
    with tarfile.open(fileobj=io.BytesIO(git(repo, "archive", "--format=tar", commit))) as tf:
        for member in tf:
            if member.isdir():
                path_name(member.name.rstrip("/"))
                continue
            name = path_name(member.name)
            if name in result:
                raise Refused(f"duplicate archive path: {name!r}")
            if member.issym():
                try:
                    data = member.linkname.encode("utf-8", "strict")
                except UnicodeError as exc:
                    raise Refused(f"symlink target is not UTF-8: {name!r}") from exc
                if b"\0" in data or not data:
                    raise Refused(f"unrepresentable symlink: {name!r}")
                result[name] = Entry("120000", data)
            elif member.isfile():
                result[name] = Entry("100755" if member.mode & 0o111 else "100644",
                                     tf.extractfile(member).read())
            else:
                raise Refused(f"unsupported archive entry: {name!r}")
    for name in result:
        if any(str(parent) in result for parent in PurePosixPath(name).parents):
            raise Refused(f"archive path descends through a file or symlink: {name!r}")
    return result


def observed(root):
    result = {}

    def walk(folder, prefix=""):
        for child in os.scandir(folder):
            if not prefix and child.name == ".mochi":
                continue
            name = prefix + child.name
            info = child.stat(follow_symlinks=False)
            if stat.S_ISLNK(info.st_mode):
                result[name] = Entry("120000", os.fsencode(os.readlink(child.path)))
            elif stat.S_ISDIR(info.st_mode):
                walk(child.path, name + "/")
            elif stat.S_ISREG(info.st_mode):
                result[name] = Entry("100755" if info.st_mode & 0o111 else "100644",
                                     Path(child.path).read_bytes())
            else:
                raise Refused(f"unexpected checkout entry: {name!r}")

    walk(root)
    return result


def check_tree(root, wanted):
    actual = observed(root)
    missing = sorted(wanted.keys() - actual.keys())
    extra = sorted(actual.keys() - wanted.keys())
    changed = sorted(p for p in wanted.keys() & actual.keys() if wanted[p] != actual[p])
    if missing or extra or changed:
        raise TreeMismatch(f"checkout differs from git archive: missing={missing[:5]!r} "
                           f"extra={extra[:5]!r} bytes_or_mode={changed[:5]!r}",
                           len(missing) + len(extra) + len(changed))
    return len(wanted)


def materialize(root, tree):
    # Only our fresh workspace. Remove links themselves; never follow one while
    # replacing a file with a directory or vice versa. Do not extract tar paths.
    for child in root.iterdir():
        if child.name == ".mochi":
            continue
        if child.is_symlink() or not child.is_dir():
            child.unlink()
        else:
            shutil.rmtree(child)
    for name, entry in sorted(tree.items()):
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if entry.mode == "120000":
            path.symlink_to(os.fsdecode(entry.data))
        else:
            path.write_bytes(entry.data)
            path.chmod(0o755 if entry.mode == "100755" else 0o644)


def manifest(tree):
    return {p: {"mode": e.mode, "bytes": len(e.data),
                "sha256": hashlib.sha256(e.data).hexdigest()} for p, e in sorted(tree.items())}


def save_record(path, record):
    tmp = path.with_name(path.name + ".tmp")
    with tmp.open("w") as handle:
        json.dump(record, handle, indent=1, ensure_ascii=False)
        handle.write("\n")
        handle.flush()
        os.fsync(handle.fileno())
    tmp.replace(path)


def clean_env():
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("MOCHI_", "MOCHID_")) and k not in ("GIT_DIR", "GIT_WORK_TREE")}
    env.update(MOCHI_AUTO_UPGRADE="0", MOCHI_NO_MIRROR="1", MOCHI_TYPED_RESOLVE="0",
               MOCHI_RESOLVE_RETRY="0", MOCHI_LOCK_WAIT="0")
    return env


class Client:
    def __init__(self, store, exe, temporary, mapped, daemon_exe, daemon_log):
        self.store, self.exe = store, exe
        self.work = temporary / "client"
        self.work.mkdir()
        self.token = temporary / "private-token"
        self.token.write_text(secrets.token_hex(32))
        self.token.chmod(0o600)
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            self.port = sock.getsockname()[1]
        self.url = f"http://127.0.0.1:{self.port}"
        self.env = clean_env()
        self.env.update(MOCHI_TOKEN=self.token.read_text(), LEAN_NUM_THREADS="6")
        self.mode = "--mapped" if mapped else "--no-mapped"
        self.daemon_exe, self.daemon_log = daemon_exe, daemon_log
        self.mapped, self.daemon, self.output = mapped, None, None

    def start(self, initial_log):
        # Probe while exclusively locked, then recheck AFTER our daemon holds
        # the lock. A writer winning the startup gap cannot be silently adopted.
        with (self.store / ".mochi/lock").open("a+b") as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as exc:
                raise Refused("store is locked; stop its daemon before this offline import") from exc
            if os.path.lexists(self.store / ".mochi/dirty"):
                raise Refused("store needs recovery; recover and record the import point first")
            if (self.store / ".mochi/log").read_bytes() != initial_log:
                raise Refused("store moved past the recorded import point; nothing imported")
            with (self.store / ".mochi/objects").open("rb") as handle:
                objects = hashlib.file_digest(handle, "sha256").hexdigest()
        self.output = self.daemon_log.open("wb")
        self.daemon = subprocess.Popen(
            [str(self.daemon_exe), "serve", "--hot", "--footprint" if self.mapped else "--no-mapped",
             "--plan-pool", "1", "--port", str(self.port), "--token-file", str(self.token)],
            cwd=self.store, env=self.env, stdout=self.output, stderr=subprocess.STDOUT)
        deadline = time.monotonic() + 300
        while "ready on" not in self.daemon_log.read_text(errors="replace"):
            if self.daemon.poll() is not None:
                raise Refused(f"private daemon failed to boot; inspect {self.daemon_log}")
            if time.monotonic() >= deadline:
                raise Refused(f"private daemon boot timed out; inspect {self.daemon_log}")
            time.sleep(.05)
        with (self.store / ".mochi/objects").open("rb") as handle:
            same_objects = hashlib.file_digest(handle, "sha256").hexdigest() == objects
        if (self.store / ".mochi/log").read_bytes() != initial_log or not same_objects:
            raise Refused("store changed during daemon startup; nothing imported")
        # This private authenticated daemon now holds .mochi/lock for the WHOLE
        # import. Only this tool knows its random token. Ordinary local writers
        # cannot acquire the lock, and no production service is stopped/restarted.

    def close(self):
        if self.daemon is not None and self.daemon.poll() is None:
            self.daemon.terminate()
            try:
                self.daemon.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.daemon.kill()
                self.daemon.wait()
        if self.output is not None:
            self.output.close()

    def call(self, *args):
        return run([str(self.exe), *args, self.mode, "--remote", self.url], cwd=self.work, env=self.env)

    def rows(self):
        return json.loads(self.call("log", "--json"))["changes"]

    def checkout(self, name, base):
        reply = json.loads(self.call("workspace", "new", name, "--base", str(base), "--json"))
        if reply.get("ok") is not True or reply.get("base") != base or reply.get("conflicted") != []:
            raise Refused("checkout has wrong base or unresolved conflicts")
        return self.work / "ws" / name

    def log_hash(self):
        return hashlib.sha256((self.store / ".mochi/log").read_bytes()).hexdigest()


def import_range(args):
    store, repo, exe, record_path = (Path(x).expanduser().resolve()
                                   for x in (args.store, args.git, args.mochi, args.record))
    if record_path.exists() or record_path.with_name(record_path.name + ".tmp").exists():
        raise Refused("record already exists; inspect it and choose a new record, never overwrite progress")
    if not (store / ".mochi" / "objects").is_file() or not (store / ".mochi" / "log").is_file():
        raise Refused("--store must be an existing full local store, not a workspace/checkpoint clone")
    if store in record_path.parents or repo in record_path.parents:
        raise Refused("keep --record outside the store and read-only Git repository")
    initial_log = (store / ".mochi" / "log").read_bytes()
    if hashlib.sha256(initial_log).hexdigest() != args.expect_log_sha256:
        raise Refused("store moved past the recorded import point (log SHA256 mismatch); nothing written")
    start, end = commit_id(repo, args.start), commit_id(repo, args.to)
    history = git(repo, "rev-list", "--first-parent", "--reverse", end).decode("ascii").splitlines()
    if start not in history:
        raise Refused("--from is not on --to's first-parent chain")
    commits = history[history.index(start) + 1:]
    # Validate the entire range and representability before any landing.
    labels = []
    for commit in commits:
        author, email, subject = git(repo, "show", "-s", "--format=%an%x00%ae%x00%s", commit
                                     ).decode("utf-8", "strict").rstrip("\n").split("\0", 2)
        if not author or (args.author and author != args.author):
            raise Refused(f"unexpected author at {commit}: {author!r}")
        archive(repo, commit)
        labels.append((author, email, f"{subject} (git {commit})"))
    baseline = archive(repo, start)
    record_path.parent.mkdir(parents=True, exist_ok=True)
    record = {"format": 1, "status": "checking", "git": str(repo), "store": str(store),
              "from": start, "to": end, "base": args.base, "mode": "mapped" if args.mapped else "loaded",
              "initial_log_sha256": args.expect_log_sha256, "commits": [], "mismatches": 0}
    save_record(record_path, record)
    started = time.monotonic()
    name_prefix = "git-import-" + uuid.uuid4().hex[:12]
    with tempfile.TemporaryDirectory(prefix="mogi-incremental-") as temporary:
        client = Client(store, exe, Path(temporary), args.mapped,
                        Path(args.mochid).expanduser().resolve(), record_path.with_suffix(".daemon.log"))
        try:
            client.start(initial_log)
            rows = client.rows()
            if not rows or max(r["id"] for r in rows) != args.base:
                raise Refused("recorded base is not the store's last change; nothing imported")
            name = name_prefix + "-0"
            workspace = client.checkout(name, args.base)
            record["baseline_paths_checked"] = check_tree(workspace, baseline)
            record["status"] = "importing"
            save_record(record_path, record)
            for index, (commit, (author, email, intent)) in enumerate(zip(commits, labels), 1):
                tree = archive(repo, commit)
                materialize(workspace, tree)
                before_ids = {r["id"] for r in rows}
                tick = time.monotonic()
                stdout = client.call("land", "--agent", author, "--intent", intent, name, "--json").decode("utf-8")
                # Ordinary mode-bearing land prints its JSON report followed
                # by the mode follow-up's `change N landed` acknowledgement.
                reply, consumed = json.JSONDecoder().raw_decode(stdout)
                # The command may have committed before any later verification
                # error. Always retain the acknowledged log and reply first.
                step = {"git": commit, "author": author, "email": email, "intent": intent,
                        "reply": reply, "mode_ack": stdout[consumed:].strip(),
                        "log_sha256": client.log_hash(), "verified": False}
                record["commits"].append(step)
                save_record(record_path, record)
                if reply.get("ok") is not True or reply.get("flags") != ["clean"]:
                    raise Refused(f"ordinary landing was not clean at {commit}")
                rows = client.rows()
                added = [r for r in rows if r["id"] not in before_ids]
                if (len(added) not in (1, 2) or
                        any(r["agent"] != author or commit not in r["intent"] for r in added) or
                        reply["change"] != min(r["id"] for r in added)):
                    raise Refused(f"unexpected ordinary landing metadata at {commit}")
                final = max(r["id"] for r in added)
                expected_ack = f"change {final} landed" if len(added) == 2 else ""
                if step["mode_ack"] != expected_ack:
                    raise Refused(f"unexpected mode follow-up acknowledgement at {commit}")
                step["changes"] = added
                step["final_change"] = final
                next_name = name_prefix + f"-{index}"
                checkout = client.checkout(next_name, final)
                step["paths_checked"] = check_tree(checkout, tree)
                step["manifest"] = manifest(tree)
                step["verified"] = True
                step["wall_s"] = round(time.monotonic() - tick, 3)
                save_record(record_path, record)
                print(f"{index}/{len(commits)} {commit} -> change {final}: "
                      f"{len(tree)} paths, bytes and modes match", flush=True)
                check_tree(workspace, tree)
                # A mode follow-up can leave the ordinary landing workspace's
                # marker at its content change. Both trees were just checked;
                # discard only this tool's fresh, fully verified scratch copy.
                client.call("workspace", "rm", name, "--discard-unlanded")
                name, workspace = next_name, checkout
            client.call("workspace", "rm", name, "--discard-unlanded")
            record.update(status="done", final_log_sha256=client.log_hash(),
                          wall_s=round(time.monotonic() - started, 3))
            save_record(record_path, record)
        except Exception as exc:
            if isinstance(exc, TreeMismatch):
                record["mismatches"] += exc.count
            record.update(status="interrupted" if record["commits"] else "refused", error=str(exc),
                          wall_s=round(time.monotonic() - started, 3))
            save_record(record_path, record)
            raise
        finally:
            client.close()
    print(f"imported {len(commits)} commits; mismatches 0; record {record_path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--store", required=True, help="existing local store directory; daemon must be stopped")
    parser.add_argument("--git", required=True, help="read-only source Git repository")
    parser.add_argument("--from", dest="start", required=True, help="last imported Git commit")
    parser.add_argument("--to", required=True, help="pinned first-parent tip to append")
    parser.add_argument("--base", required=True, type=int, help="recorded Mochi change at the import point")
    parser.add_argument("--expect-log-sha256", required=True, help="SHA256 of the exact recorded .mochi/log")
    parser.add_argument("--author", help="refuse unless every source commit has this author name")
    parser.add_argument("--mochi", default=str(Path(__file__).resolve().parents[1] / "spec/.lake/build/bin/mochi"))
    parser.add_argument("--mochid", default=str(Path(__file__).resolve().parents[1] / "spec/.lake/build/bin/mochid"),
                        help="native daemon; only a private loopback instance is started")
    parser.add_argument("--record", required=True, help="new progress/evidence JSON, outside the store")
    parser.add_argument("--no-mapped", dest="mapped", action="store_false", help="test the loaded reader instead")
    args = parser.parse_args()
    try:
        import_range(args)
    except (Refused, OSError, ValueError, UnicodeError, tarfile.TarError) as exc:
        print(f"mogi-incremental: REFUSED: {exc}\n"
              "Completed ordinary landings remain; inspect --record before any retry. "
              "No refresh/rebase was attempted.", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
