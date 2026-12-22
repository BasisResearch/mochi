#!/usr/bin/env python3
"""Which checks must run again after `mochi refresh`? Only those whose recorded inputs changed.

    tools/revalidate.py plan WS --suite SUITE.json --refresh REFRESH.json
    tools/revalidate.py run  WS --suite SUITE.json --refresh REFRESH.json [--log LOG]

REFRESH.json is the output of `mochi refresh WS --json`. Pass `--refresh none` when
the tree in WS is the one to judge and no landing is being resolved. LOG is the log of
a running `tools/linux/mochi-reads` (default: $MOCHI_READS_LOG). Without one every check runs.

SUITE.json: {"checks": [{"name": "graph", "argv": ["python3", "tools/graph_reads_check.py"],
                         "env": {}, "hermetic": true}]}
Checks run in WS. `"hermetic": true` states that the result depends only on argv, env, the
names, executable bits and contents of the files in WS, and things outside WS that stay as
they are: no network, clock or unseeded randomness, and no size or mtime taken by `stat`.
Nothing here sees a change outside WS, such as an upgraded library. Delete the evidence then.

`run` records, for each check that passes, the files it opened in WS and their SHA-256.
A check is reused only if that evidence is complete and still matches. Everything else
runs. Builds are left to Lake: a check that opened `.lake` is never reused.

Exit codes: `plan` 0 nothing to run, 4 something to run. `run` 0 all passed, 1 a check
failed. Both 2 on a usage error. JSON goes to stdout, the checks' own output to stderr.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import stat
import subprocess
import sys
import time

SCHEMA = 1
BARRIER_SECONDS = 10          # as Mochi.Shell.ReadHook waits
CAPTURE_HEADER = b"mochi-reads 2\n"  # an older capture drops events without saying so
RACY_NS = 50_000_000          # a ctime this close to the start may hide a later write
KEPT_ENV = ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR")


class Incomplete(Exception):
    """The evidence cannot support reuse. The message says why."""


# The tree

def internal(rel):
    """Mochi's and git's own files, as `ReadCapture.internal` has them."""
    top = rel.split("/", 1)[0]
    return top == ".git" or top.startswith(".mochi")


def under(root, path):
    return path.startswith(root.rstrip("/") + "/")


def refuse_links(directory, device):
    """Opens through a link out of a `.lake`, or in a file system mounted there, are not logged as its files."""
    pending = [directory]
    while pending:
        with os.scandir(pending.pop()) as entries:
            for entry in entries:
                if entry.is_symlink():
                    raise Incomplete(f"link in Lake's directory: {entry.path}")
                if entry.is_dir():
                    if entry.stat().st_dev != device:
                        raise Incomplete(f"another file system in Lake's directory: {entry.path}")
                    pending.append(entry.path)


class Tree:
    """Every path in the workspace with its kind, and each file's stat. Contents are read on demand."""

    def __init__(self, root):
        self.root = root
        self.files = {}
        self.directories = {}
        self.lakes = []
        self.hashes = {}
        entries = []
        device = self.device = os.lstat(root).st_dev
        pending = [""]
        while pending:
            parent = pending.pop()
            self.directories[parent] = identity(os.lstat(os.path.join(root, parent)))
            with os.scandir(os.path.join(root, parent)) as found:
                for entry in found:
                    rel = f"{parent}/{entry.name}" if parent else entry.name
                    if internal(rel):
                        if rel == ".git":
                            entries.append((rel, "git", ""))
                        continue
                    if not rel.isprintable():      # also undecodable names
                        raise Incomplete(f"path the capture log cannot carry: {rel!r}")
                    info = entry.stat(follow_symlinks=False)
                    if info.st_dev != device:
                        raise Incomplete(f"another file system, not captured: {rel}")
                    if stat.S_ISLNK(info.st_mode):
                        if not under(root, os.path.realpath(entry.path)):
                            raise Incomplete(f"link out of the workspace: {rel}")
                        entries.append((rel, "link", os.readlink(entry.path)))
                    elif stat.S_ISDIR(info.st_mode):
                        entries.append((rel, "dir", ""))
                        if entry.name == ".lake":
                            self.lakes.append(entry.path)
                            continue
                        pending.append(rel)
                    elif stat.S_ISREG(info.st_mode):
                        entries.append((rel, "exec" if info.st_mode & 0o111 else "file", ""))
                        self.files[rel] = identity(info)
                    else:
                        raise Incomplete(f"not a file, directory or link: {rel}")
        entries.sort()
        self.names = hashlib.sha256(json.dumps(entries).encode()).hexdigest()

    def hash(self, rel):
        if rel not in self.hashes:
            if rel not in self.files:
                raise Incomplete(f"no such file: {rel}")
            self.hashes[rel] = hash_file(os.path.join(self.root, rel), self.files[rel])
        return self.hashes[rel]


def identity(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)


def hash_file(path, expected=None):
    digest = hashlib.sha256()
    with open(path, "rb") as source:
        if expected is not None and identity(os.fstat(source.fileno())) != expected:
            raise Incomplete(f"changed while being checked: {path}")
        for block in iter(lambda: source.read(1 << 16), b""):
            digest.update(block)
        if expected is not None and identity(os.fstat(source.fileno())) != expected:
            raise Incomplete(f"changed while being checked: {path}")
    return digest.hexdigest()


# The capture log

class NoBarrier(Incomplete):
    """The capture is not running."""


class Capture:
    """The lines `mochi-reads` appends between two barriers."""

    def __init__(self, log, root):
        log = os.path.realpath(log)
        if under(root, log):
            raise Incomplete("the capture log is inside the workspace")
        self.root = root
        self.marks = set()
        self.partial = b""
        self.source = open(log, "rb")
        if self.source.readline() != CAPTURE_HEADER:
            self.source.close()
            raise Incomplete("the capture log is not from a mochi-reads that reports lost events")
        self.source.seek(0, os.SEEK_END)

    def close(self):
        self.source.close()

    def barrier(self):
        """Open a mark, wait until it is logged, and return the distinct lines before it.

        fanotify delivers a group's events in order, so every earlier open is in them.
        """
        rel = f".mochi/.revalidate-{os.getpid()}-{time.monotonic_ns()}"
        path = os.path.join(self.root, rel)
        self.marks.add(rel)
        lines = set()
        try:
            with open(path, "xb"):
                pass
            with open(path, "rb"):
                pass
            deadline = time.monotonic() + BARRIER_SECONDS
            while time.monotonic() < deadline:
                self.partial += self.source.readline()
                if not self.partial.endswith(b"\n"):
                    time.sleep(0.002)
                    continue
                line, self.partial = self.partial[:-1], b""
                parts = line.split(b" ", 3)
                if len(parts) == 4 and parts[0] == b"%d" % os.getpid() and parts[3] == os.fsencode(path):
                    return lines
                lines.add(line)
            raise NoBarrier("the capture never logged the barrier")
        finally:
            if os.path.exists(path):
                os.unlink(path)

    def reads(self, lines):
        """The workspace files opened in these lines, by any process."""
        found = set()
        for line in lines:
            if line == b"lost":
                raise Incomplete("the capture lost events")
            try:
                pid, kind, what, path = line.decode().split(" ", 3)
            except ValueError:                     # also a UnicodeDecodeError
                raise Incomplete("unreadable line in the capture log") from None
            if not pid.isdecimal() or kind not in ("o", "r") or what not in ("f", "d"):
                raise Incomplete("unreadable line in the capture log")
            if not under(self.root, path):
                continue
            rel = path[len(self.root.rstrip("/")) + 1:]
            if rel in self.marks:
                continue
            if ".lake" in rel.split("/"):
                raise Incomplete("opened Lake's outputs, which are Lake's to judge")
            if internal(rel):
                raise Incomplete(f"opened version-control internals: {rel}")
            if what == "f":                        # directories are covered by Tree.names
                found.add(rel)
                found.update(python_source(rel))
        return found


def python_source(rel):
    """Python trusts a cached .pyc after only a stat of its source, which no log shows."""
    if not rel.endswith(".pyc"):
        return []
    parent, name = os.path.split(rel)
    if os.path.basename(parent) == "__pycache__":
        return [os.path.join(os.path.dirname(parent), name.split(".", 1)[0] + ".py")]
    return [rel[:-1]]


# Suite, evidence, refresh report

def load_suite(path):
    data = json.loads(Path(path).read_text())
    checks = data.get("checks") if isinstance(data, dict) else None
    if not isinstance(checks, list):
        raise ValueError("the suite needs a list of checks")
    names = set()
    for check in checks:
        if not isinstance(check, dict) or set(check) - {"name", "argv", "env", "hermetic"}:
            raise ValueError(f"malformed check: {check!r}")
        name, argv, env = check.get("name"), check.get("argv"), check.get("env", {})
        if not isinstance(name, str) or not name or name in names:
            raise ValueError(f"missing or repeated check name: {name!r}")
        if not isinstance(argv, list) or not argv or not all(isinstance(a, str) and a for a in argv[:1]) \
                or not all(isinstance(a, str) for a in argv):
            raise ValueError(f"{name}: argv must be a nonempty list of strings")
        if not isinstance(env, dict) or not all(isinstance(v, str) for v in env.values()):
            raise ValueError(f"{name}: env must map names to strings")
        if any("\0" in s for s in [*argv, *env, *env.values()]) or any(not k or "=" in k for k in env):
            raise ValueError(f"{name}: argv or env cannot be passed to a program")
        json.dumps([name, argv, env], ensure_ascii=False).encode()      # a lone surrogate is a ValueError
        names.add(name)
    return checks


def load_evidence(path):
    """The saved records by check name. An unreadable file is no evidence."""
    try:
        data = json.loads(Path(path).read_text())
    except (OSError, ValueError, RecursionError):
        return {}
    if not isinstance(data, dict) or data.get("schema") != SCHEMA or not isinstance(data.get("checks"), dict):
        return {}
    return data["checks"]


def save_evidence(path, records):
    path = Path(path)
    temporary = path.with_name(f"{path.name}.{os.getpid()}.tmp")
    temporary.write_text(json.dumps({"schema": SCHEMA, "checks": records}, sort_keys=True) + "\n")
    os.replace(temporary, path)


def refresh_problem(root, report):
    """Why this report does not show that WS was refreshed and is still on that base."""
    if report == "none":
        return None
    try:
        data = json.loads(Path(report).read_text())
        base = Path(root, ".mochi/base").read_text().strip()
    except (OSError, ValueError, RecursionError):
        return "unreadable refresh report or workspace base"
    if not isinstance(data, dict) or data.get("ok") is not True or data.get("exit") != 0 \
            or type(data.get("base")) is not int:
        return "the refresh did not succeed"
    if base != str(data["base"]):
        return f"the workspace is on {base!r}, not the refreshed base {data['base']}"
    return None


# Deciding

def environment(check):
    """The variables a check is given, all of which are in its key."""
    env = {name: os.environ[name] for name in KEPT_ENV if name in os.environ}
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.update(check.get("env", {}))
    return env


def check_key(root, check):
    """The check's identity apart from its workspace inputs."""
    env, program = environment(check), check["argv"][0]
    path = os.path.join(root, program) if "/" in program else shutil.which(program, path=env.get("PATH", ""))
    if path is None:
        raise Incomplete(f"no such program: {program}")
    path = os.path.realpath(path)
    system = os.uname()
    parts = [SCHEMA, root, check["argv"], sorted(env.items()), path, hash_file(path),
             system.sysname, system.release, system.version, system.machine]
    return hashlib.sha256(json.dumps(parts).encode()).hexdigest()


def reason_to_run(check, record, key, tree):
    """None if the record proves the check would pass again on this tree, else why it must run."""
    if check.get("hermetic") is not True:
        return "not declared hermetic"
    if record is None:
        return "no evidence"
    if not isinstance(record, dict) or not isinstance(record.get("reads"), dict):
        return "malformed evidence"
    if record.get("key") != key:
        return "command, environment, program or machine changed"
    if record.get("names") != tree.names:
        return "a path was added, removed or changed kind"
    changed = [rel for rel, digest in sorted(record["reads"].items()) if tree.hash(rel) != digest]
    if changed:
        return "changed: " + ", ".join(changed[:5]) + (f" and {len(changed) - 5} more" if len(changed) > 5 else "")
    return None


def plan(root, suite, records, problem):
    """{check name: None to reuse, or the reason to run it}"""
    if problem is None:
        try:
            tree = Tree(root)
        except (Incomplete, OSError) as error:
            problem = str(error)
    if problem is not None:
        return {check["name"]: problem for check in suite}
    verdicts = {}
    for check in suite:
        try:
            verdicts[check["name"]] = reason_to_run(check, records.get(check["name"]), check_key(root, check), tree)
        except (Incomplete, OSError) as error:
            verdicts[check["name"]] = str(error)
    return verdicts


# Running

def execute(root, check):
    """Run it. Returns the forge telemetry's measures (elapsed ms, peak MB, exit) and
    whether a process it started is still alive."""
    started = time.monotonic_ns()
    try:
        child = subprocess.Popen(check["argv"], cwd=root, env=environment(check), stdin=subprocess.DEVNULL,
                                 stdout=sys.stderr, stderr=sys.stderr, start_new_session=True)
    except OSError as error:
        print(f"revalidate: {check['name']}: {error}", file=sys.stderr)
        return dict(op=check["name"], elapsed_ms=0, peak_mb=0, exit=127), False
    try:
        _, status, usage = os.wait4(child.pid, 0)
    except BaseException:
        os.killpg(child.pid, signal.SIGKILL)
        child.wait()
        raise
    child.returncode = os.waitstatus_to_exitcode(status)
    elapsed = (time.monotonic_ns() - started) / 1e6
    try:
        os.killpg(child.pid, 0)
        alive = True
    except ProcessLookupError:
        alive = False
    except PermissionError:
        alive = True
    peak = usage.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
    return dict(op=check["name"], elapsed_ms=round(elapsed, 2), peak_mb=round(peak, 1),
                exit=child.returncode), alive


def observe(root, check, log):
    """Run the check. Returns its measures, a record if the evidence is complete, and whether to go on capturing."""
    capture = record = why = None
    working = bool(log)
    try:
        try:
            if check.get("hermetic") is not True:
                raise Incomplete("not declared hermetic")
            if not log:
                raise Incomplete("no read capture")
            capture = Capture(log, root)
            began = time.time_ns()
            before = Tree(root)
            for lake in before.lakes:
                refuse_links(lake, before.device)
            key = check_key(root, check)
            capture.barrier()
        except (Incomplete, OSError) as error:
            why = str(error)
            working = working and not isinstance(error, NoBarrier)
        result, alive = execute(root, check)
        if why is None:
            try:
                if result["exit"] != 0:
                    raise Incomplete("the check failed")
                if alive:
                    raise Incomplete("a process it started is still running")
                reads = capture.reads(capture.barrier())
                after = Tree(root)
                if after.names != before.names or after.directories != before.directories:
                    raise Incomplete("the tree's paths changed during the check")
                hashes = {}
                for rel in sorted(reads):
                    if rel not in before.files:
                        raise Incomplete(f"opened a file that is not in the tree: {rel}")
                    if after.files[rel] != before.files[rel] or before.files[rel][-1] > began - RACY_NS \
                            or before.files[rel][-1] % 1_000_000_000 == 0:       # whole seconds hide a later write
                        raise Incomplete(f"may have changed during the check: {rel}")
                    hashes[rel] = after.hash(rel)
                record = dict(key=key, names=before.names, reads=hashes)
            except (Incomplete, OSError) as error:
                why = str(error)
    finally:
        if capture is not None:
            capture.close()
    result["evidence"] = why or "recorded"
    return result, record, working


def run(root, suite, evidence, problem, log):
    records = load_evidence(evidence)
    names = {check["name"] for check in suite}
    records = {name: record for name, record in records.items() if name in names}
    reasons, runs = {}, []
    verdicts = plan(root, suite, records, problem)
    while True:
        due = [c for c in suite if c["name"] not in reasons and verdicts[c["name"]] is not None]
        if not due:
            break
        for check in due:
            name = check["name"]
            reasons[name] = verdicts[name]
            records.pop(name, None)
            result, record, working = observe(root, check, log)
            log = log if working else None      # do not wait for a dead capture again
            runs.append(result)
            if record is not None:
                records[name] = record
        # A check may have written an input of one that was to be reused.
        verdicts = plan(root, suite, records, problem)
    if runs:
        try:
            save_evidence(evidence, records)
        except OSError as error:
            print(f"revalidate: evidence not saved: {error}", file=sys.stderr)
    return reasons, runs


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("plan", "run"))
    parser.add_argument("workspace")
    parser.add_argument("--suite", required=True)
    parser.add_argument("--refresh", required=True, metavar="REPORT", help="`mochi refresh --json` output, or none")
    parser.add_argument("--evidence", help="default: WS/.mochi/revalidate.json")
    parser.add_argument("--log", default=os.environ.get("MOCHI_READS_LOG"))
    options = parser.parse_args(argv)
    root = os.path.realpath(options.workspace)
    if not os.path.isdir(os.path.join(root, ".mochi")):
        parser.error(f"not a Mochi workspace: {options.workspace}")
    try:
        suite = load_suite(options.suite)
    except (OSError, ValueError, RecursionError) as error:
        parser.error(f"{options.suite}: {error}")
    evidence = options.evidence or os.path.join(root, ".mochi/revalidate.json")
    problem = refresh_problem(root, options.refresh)
    if options.command == "plan":
        verdicts = plan(root, suite, load_evidence(evidence), problem)
        reasons = {name: reason for name, reason in verdicts.items() if reason is not None}
        output, code = {}, 4 if reasons else 0
    else:
        reasons, runs = run(root, suite, evidence, problem, options.log)
        output, code = {"runs": runs}, 1 if any(r["exit"] != 0 for r in runs) else 0
    print(json.dumps({
        "ok": code != 1,
        "rerun": [{"name": c["name"], "reason": reasons[c["name"]]} for c in suite if c["name"] in reasons],
        "reused": [c["name"] for c in suite if c["name"] not in reasons],
        **output, "exit": code}))
    return code


if __name__ == "__main__":
    sys.exit(main())
