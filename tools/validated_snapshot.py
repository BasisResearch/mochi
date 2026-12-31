#!/usr/bin/env python3
"""Checkout of the newest landed change whose required checks passed.

    validated_snapshot.py check N   --policy P.json --evidence DIR --box-history FILE [--remote URL]
    validated_snapshot.py select WS --policy P.json --evidence DIR --box-history FILE [--remote URL]

`check` runs every check the policy requires in a fresh checkout of change N and
records the result in DIR/N.json. `select` checks out, as workspace WS, the
newest change with acceptable evidence. Neither lands anything or moves main,
and no other command reads the evidence. See docs/mochid.md, "Validated
snapshots".
"""
import argparse
import contextlib
import fcntl
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import time
import uuid

sys.dont_write_bytecode = True
from checked_history import clean, closure, context

FORMAT = 1
HEX64 = re.compile(r"[0-9a-f]{64}")
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*")
RECORD = re.compile(r"([1-9][0-9]*)\.json")
MAX_RECORD = 1 << 20
# Names the core never records (Mochi.Impl.Cli.skipDir), so never part of a change.
SKIP = {".mochi", ".git", ".lake", "__pycache__"}


class Refused(RuntimeError):
    pass


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def parse_json(data, what):
    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError("duplicate key")
        return result
    try:
        return json.loads(data, object_pairs_hook=unique)
    except ValueError as error:
        raise Refused(f"{what} is not valid JSON ({error})")


# --- policy ------------------------------------------------------------------

def load_policy(path):
    policy = parse_json(Path(path).read_bytes(), "policy")
    if not isinstance(policy, dict) or set(policy) - {"format", "checks", "tools", "env"}:
        raise Refused("policy has unknown fields")
    if type(policy.get("format")) is not int or policy["format"] != FORMAT:
        raise Refused(f"policy format must be {FORMAT}")
    checks = policy.get("checks")
    if not isinstance(checks, list) or not checks:
        raise Refused("policy requires no checks")
    for check in checks:
        if not isinstance(check, dict) or set(check) != {"name", "argv", "timeout_sec"}:
            raise Refused("each check needs exactly name, argv and timeout_sec")
        if not isinstance(check["name"], str) or not NAME.fullmatch(check["name"]):
            raise Refused("invalid check name")
        argv = check["argv"]
        if not isinstance(argv, list) or not argv or not all(isinstance(a, str) and "\0" not in a for a in argv):
            raise Refused(f"check {check['name']}: argv must be a nonempty list of strings")
        if type(check["timeout_sec"]) is not int or check["timeout_sec"] <= 0:
            raise Refused(f"check {check['name']}: timeout_sec must be a positive integer")
    names = [c["name"] for c in checks]
    if len(set(names)) != len(names):
        raise Refused("check names must be unique")
    tools, env = policy.get("tools", []), policy.get("env", {})
    if not isinstance(tools, list) or not all(isinstance(t, str) and t for t in tools):
        raise Refused("policy tools must be a list of names or absolute paths")
    if not isinstance(env, dict) or not all(isinstance(v, str) for v in env.values()):
        raise Refused("policy env must map names to strings")
    return policy


# A validated snapshot must not inherit the caller's PATH, so a check runs on a fixed
# minimal search path rather than os.environ["PATH"]. "/usr/bin:/bin" is the right idea
# and the wrong constant: it encodes an FHS layout, and on a host that does not use one
# the checks cannot find the utilities they name. Measured on this NixOS box, /usr/bin
# holds exactly one file (env) and /bin exactly one (sh), with everything else under
# /run/current-system/sw/bin -- so `grep -q good tracked` died with "grep: command not
# found" and exit 127, and validated_snapshot_test could not run at all. (`test` passed
# only because it is a shell builtin, which is why the failure looked selective.)
FHS_BIN = ("/usr/bin", "/bin")

# Enough to tell an FHS layout from one that only keeps the two compatibility entries.
# `sh` and `env` exist on NixOS; `grep` is the one that exposed this.
CORE_UTILITIES = ("sh", "env", "grep", "sed", "awk", "cat")


@functools.lru_cache(maxsize=1)
def default_search_path():
    """The standard utilities' directories, FHS first.

    FHS directories stay FIRST and are always present, so on an FHS host every name
    resolves exactly as it did and no policy digest moves. A directory is appended only
    for a core utility those two cannot supply, found once through the ambient PATH --
    the only way to learn where this system keeps them. A policy that needs an exact
    search path still pins env.PATH and is untouched by any of this.

    This does not make the digest machine-dependent: `policy_digest` already binds each
    resolved executable's absolute path AND its sha256, so it has always differed between
    machines with different binaries. What changes is only that the checks can be found.
    """
    dirs = list(FHS_BIN)
    for name in CORE_UTILITIES:
        if shutil.which(name, path=os.pathsep.join(dirs)):
            continue
        found = shutil.which(name)
        if found is None:
            continue
        folder = os.path.dirname(os.path.abspath(found))
        if folder not in dirs:
            dirs.append(folder)
    return os.pathsep.join(dirs)


def search_path(policy):
    return policy.get("env", {}).get("PATH", default_search_path())


def executable(policy, name):
    """The file a check runs, or None if it is a path inside the checkout."""
    if "/" in name and not name.startswith("/"):
        if ".." in name.split("/"):
            raise Refused(f"{name}: a checkout-relative executable cannot use ..")
        return None
    found = shutil.which(name, path=search_path(policy))
    if found is None or not os.path.isabs(found):
        raise Refused(f"required executable {name} was not found on the policy's PATH")
    return found


def policy_digest(policy):
    """Binds the checks, their environment, the executables outside the checkout
    and this checker. Executables inside the checkout are bound by its digest."""
    outside = {}
    for name in [c["argv"][0] for c in policy["checks"]] + policy.get("tools", []):
        found = executable(policy, name)
        if found is not None:
            outside[name] = [found, file_sha(found)]
    return sha(canonical({"policy": policy, "executables": outside,
                          "checker": file_sha(os.path.abspath(__file__)),
                          "history": file_sha(Path(__file__).with_name("checked_history.py"))}))


# --- integrated state --------------------------------------------------------

def landed_rows(text):
    log = parse_json(text, "the change log")
    rows = {}
    for row in log.get("changes", ()) if isinstance(log, dict) else ():
        if row["landed"] is not True:
            continue
        n, deps = row["id"], row["deps"]
        if type(n) is not int or n in rows or not all(type(d) is int and d < n for d in deps):
            raise Refused("the change log is malformed")
        rows[n] = row
    if not rows:
        raise Refused("main has no landed changes")
    return rows


def frontier(rows):
    return sorted(set(rows) - {d for row in rows.values() for d in row["deps"]})


def ancestry(rows, n):
    try:
        return sorted(closure({i: r["deps"] for i, r in rows.items()}, n))
    except RuntimeError as error:
        raise Refused(str(error)) from error


def integrates_all(rows, n):
    """Does N's own snapshot contain every change landed up to N? On a fork the
    later branch does not, until a merge joins them."""
    return ancestry(rows, n) == sorted(k for k in rows if k <= n)


def history_digest(rows, n):
    digest = hashlib.sha256()
    for k in sorted(k for k in rows if k <= n):
        row = rows[k]
        digest.update(canonical([k, row["deps"], row["writes"], row["agent"], row["intent"]]) + b"\n")
    return digest.hexdigest()


def entry(path):
    mode = os.lstat(path).st_mode
    if stat.S_ISLNK(mode):
        return ["link", sha(os.fsencode(os.readlink(path)))]
    if stat.S_ISREG(mode):
        return ["exec" if mode & stat.S_IXUSR else "file", file_sha(path)]
    raise Refused(f"{path} is neither a regular file nor a link")


def manifest(root):
    """Path, kind (file, exec or link) and content hash of every checked-out file."""
    def fail(error):
        raise error
    result = {}
    for where, dirs, files in os.walk(root, onerror=fail):
        links = [d for d in dirs if os.path.islink(os.path.join(where, d))]
        dirs[:] = [d for d in dirs if d not in SKIP and d not in links]
        for name in files + links:
            path = os.path.join(where, name)
            result[os.path.relpath(path, root)] = entry(path)
    return result


def state_digest(files):
    return sha(canonical(files))


# --- evidence ----------------------------------------------------------------

def trusted_stat(info, what):
    if info.st_uid != os.geteuid() or info.st_mode & 0o022:
        raise Refused(f"{what} is untrusted: it must belong to this user and not be group- or world-writable")


def trusted_dir(path):
    info = os.lstat(path)
    if not stat.S_ISDIR(info.st_mode):
        raise Refused("evidence is not a directory")
    trusted_stat(info, "evidence directory")


def read_record(path):
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as error:
        raise Refused(f"evidence cannot be read ({error.strerror})")
    with os.fdopen(fd, "rb") as handle:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode):
            raise Refused("evidence is not a regular file")
        trusted_stat(info, "evidence file")
        data = handle.read(MAX_RECORD + 1)
    if len(data) > MAX_RECORD:
        raise Refused("evidence is too large")
    return data


def write_record(directory, n, record):
    temp = directory / f".{n}.{uuid.uuid4().hex}.tmp"
    try:
        fd = os.open(temp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(fd, "wb") as handle:
            handle.write(json.dumps(record, indent=1, sort_keys=True).encode() + b"\n")
            handle.flush()
            os.fsync(fd)
        os.replace(temp, directory / f"{n}.json")
    finally:
        with contextlib.suppress(FileNotFoundError):
            temp.unlink()
    fd = os.open(directory, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def require_record(record, n, policy, digest):
    """Raise unless the record says every required check passed under this policy."""
    if not isinstance(record, dict) or type(record.get("format")) is not int or record["format"] != FORMAT:
        raise Refused("unknown evidence format")
    if type(record.get("at")) is not int or record["at"] != n:
        raise Refused("evidence names another change")
    if record.get("policy") != digest:
        raise Refused("stale: the policy, an executable or the checker changed")
    if record.get("status") != "passed":
        raise Refused(f"required checks did not complete successfully (status {record.get('status')!r})")
    for field in ("state", "history"):
        if not isinstance(record.get(field), str) or not HEX64.fullmatch(record[field]):
            raise Refused(f"partial: no valid {field} digest")
    checks = record.get("checks")
    if (not isinstance(checks, list) or not all(isinstance(c, dict) for c in checks)
            or [c.get("name") for c in checks] != [c["name"] for c in policy["checks"]]):
        raise Refused("partial: the recorded checks are not exactly the required ones")
    if not all(type(c.get("exit")) is int and c["exit"] == 0 and c.get("timeout") is False for c in checks):
        raise Refused("a required check failed")


def numbered_verdicts(path):
    rows = json.loads(path.read_text())
    if not isinstance(rows, list):
        raise ValueError("box verdict history is not a list")
    latest = {}
    for row in rows:
        if not isinstance(row, dict):
            raise ValueError("invalid box verdict row")
        n = row.get("at")
        # A later incomplete or invalid check also invalidates a prior success.
        if type(n) is int and n > 0:
            latest[n] = row
    return latest


def numbered_green(row):
    if not isinstance(row, dict):
        return False
    n = row.get("at")
    context = row.get("context")
    return (row.get("schema") == 2 and type(n) is int and n > 0 and row.get("heads") == [n]
            and row.get("ok") is True and type(row.get("exit")) is int and row.get("exit") == 0
            and row.get("checked_at") == row.get("at")
            and not any(row.get(k) for k in ("checking", "stale", "rebaselined"))
            and isinstance(context, str) and len(context) == 64
            and all(c in "0123456789abcdef" for c in context)
            and not row.get("baseline") and clean(row))


def require_box_green(history, rows, n):
    if history is None:
        raise Refused("this policy needs --box-history")
    # The existing rule for the box's own verdicts; a later red or unfinished row wins.
    row = numbered_verdicts(history).get(n)
    if not numbered_green(row):
        raise Refused("no completed green box verdict for this exact change")
    # mochi-statement-check's `context` of a numbered head: its dependency closure.
    ids = ancestry(rows, n)
    if row["context"] != context(ids):
        raise Refused("the box verdict is for a different history")
    base = row.get("from")
    if type(base) is not int or base == n or base not in ids:
        raise Refused("the box verdict has no prior green ancestor")


# --- processes ---------------------------------------------------------------

def measured(argv, timeout, **options):
    """Run argv; report exit, elapsed ms and peak RSS, the fields CLI telemetry uses."""
    start = time.monotonic()
    process = subprocess.Popen(argv, start_new_session=True, stdin=subprocess.DEVNULL, **options)
    pid, expired = 0, False

    def kill():
        # The leader is not reaped yet, so its group id cannot have been reused.
        with contextlib.suppress(ProcessLookupError, PermissionError):
            os.killpg(process.pid, signal.SIGKILL)

    try:
        while not pid:
            pid, status, usage = os.wait4(process.pid, os.WNOHANG)
            if not pid and time.monotonic() - start >= timeout:
                expired = True
                kill()
                pid, status, usage = os.wait4(process.pid, 0)
            elif not pid:
                time.sleep(.005)
    except BaseException:
        if not pid:
            kill()
            process.wait()
        raise
    process.returncode = -os.WTERMSIG(status) if os.WIFSIGNALED(status) else os.WEXITSTATUS(status)
    return dict(exit=process.returncode, timeout=expired,
                elapsed_ms=round((time.monotonic() - start) * 1000),
                peak_rss_bytes=usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024))


class Client:
    def __init__(self, mochi, root, remote):
        self.mochi, self.root = str(Path(mochi).resolve(strict=True)), Path(root).resolve(strict=True)
        self.remote = ["--remote", remote] if remote else []
        self.env = dict(os.environ, MOCHI_AUTO_UPGRADE="0")

    def call(self, *args):
        result = subprocess.run([self.mochi, *args, *self.remote], cwd=self.root, env=self.env,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode:
            why = (result.stderr or result.stdout).decode(errors="replace").strip()
            raise Refused(f"mochi {args[0]} failed ({result.returncode}): {why[-500:]}")
        return result.stdout

    def rows(self):
        return landed_rows(self.call("log", "--json"))

    def remove(self, name):
        try:
            self.call("workspace", "rm", name, "--discard-unlanded")
        except Refused as error:
            print(f"warning: could not remove workspace {name}: {error}", file=sys.stderr)

    def checkout(self, name, n):
        # A failed `workspace new` may mean the name is someone else's: leave it.
        reply = self.call("workspace", "new", name, "--base", str(n), "--json")
        path = self.root / "ws" / name
        try:
            reply = parse_json(reply, "the checkout reply")
            if reply.get("ok") is not True or reply.get("base") != n or reply.get("conflicted") != []:
                raise Refused(f"change {n} did not check out as a clean numbered snapshot")
            if (path / ".mochi/base").read_text().split() != [str(n)]:
                raise Refused(f"the checkout's base marker is not change {n}")
        except BaseException:
            self.remove(name)
            raise
        return path


# --- commands ----------------------------------------------------------------

@contextlib.contextmanager
def writer_lock(directory):
    fd = os.open(directory / ".lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise Refused("another check is writing this evidence directory")
        yield
    finally:
        os.close(fd)


def check(client, policy, directory, n, box_history):
    directory.mkdir(mode=0o700, parents=True, exist_ok=True)
    trusted_dir(directory)
    with writer_lock(directory):
        rows = client.rows()
        if n not in rows:
            raise Refused(f"change {n} is not landed on main")
        if not integrates_all(rows, n):
            raise Refused(f"change {n} does not contain every change landed before it; check the integrated root")
        require_box_green(box_history, rows, n)
        digest = policy_digest(policy)
        record = dict(format=FORMAT, at=n, status="checking", policy=digest,
                      history=history_digest(rows, n), state=None, checks=[])
        # Replaces any older pass first, so an interrupted recheck is not a pass.
        write_record(directory, n, record)
        name = "validated-" + uuid.uuid4().hex[:16]
        path = client.checkout(name, n)
        try:
            files = manifest(path)
            record["state"] = state_digest(files)
            env = {k: os.environ[k] for k in ("HOME", "TMPDIR") if k in os.environ}
            env.update(PATH=search_path(policy))
            env.update(policy.get("env", {}))
            for item in policy["checks"]:
                result = measured(item["argv"], item["timeout_sec"], cwd=path, env=env, stdout=sys.stderr,
                                  executable=executable(policy, item["argv"][0]))
                record["checks"].append(dict(result, name=item["name"]))
                if result["exit"] != 0 or result["timeout"]:
                    break
            passed = (len(record["checks"]) == len(policy["checks"])
                      and all(c["exit"] == 0 and not c["timeout"] for c in record["checks"]))
            # A check that edits its input tested something other than change N.
            for relative, old in files.items():
                if not os.path.lexists(path / relative) or entry(path / relative) != old:
                    raise Refused(f"a check modified {relative}; no evidence recorded")
            if policy_digest(policy) != digest:
                raise Refused("the policy's executables changed during the checks; no evidence recorded")
            record["status"] = "passed" if passed else "failed"
            write_record(directory, n, record)
        finally:
            client.remove(name)
    return record


def select(client, policy, directory, workspace, box_history):
    trusted_dir(directory)
    digest, rows, rejected = policy_digest(policy), client.rows(), []
    numbers = sorted((int(m.group(1)) for m in map(RECORD.fullmatch, os.listdir(directory)) if m), reverse=True)
    for n in numbers:
        try:
            data = read_record(directory / f"{n}.json")
            record = parse_json(data, "evidence")
            require_record(record, n, policy, digest)
            if n not in rows:
                raise Refused("not landed on this main")
            if not integrates_all(rows, n):
                raise Refused("partial: changes landed before it are missing from its snapshot")
            if record["history"] != history_digest(rows, n):
                raise Refused("evidence is for a different history")
            require_box_green(box_history, rows, n)
        except Refused as error:
            rejected.append(dict(at=n, reason=str(error)))
            continue
        break
    else:
        raise Refused("no landed change has acceptable evidence; nothing checked out"
                      + "".join(f"\n  {r['at']}: {r['reason']}" for r in rejected))
    path = client.checkout(workspace, n)
    try:
        if state_digest(manifest(path)) != record["state"]:
            raise Refused(f"the files of change {n} are not the ones its evidence was recorded for")
        # Evidence replaced or turned red during the checkout wins.
        if read_record(directory / f"{n}.json") != data:
            raise Refused(f"the evidence for change {n} changed during the checkout")
        require_box_green(box_history, rows, n)
    except BaseException:
        client.remove(workspace)
        raise
    return dict(selected=n, heads=frontier(rows), behind=sum(1 for k in rows if k > n),
                state=record["state"], policy=digest, workspace=str(path), rejected=rejected)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    for name, target in (("check", "change"), ("select", "workspace")):
        sub = commands.add_parser(name)
        sub.add_argument(target, type=int if target == "change" else str)
        sub.add_argument("--policy", type=Path, required=True)
        sub.add_argument("--evidence", type=Path, required=True)
        sub.add_argument("--box-history", type=Path, required=True, help="numbered statement verdicts")
        sub.add_argument("--remote")
        sub.add_argument("--root", type=Path, default=Path.cwd(), help="directory holding .mochi or ws/")
        sub.add_argument("--mochi", type=Path,
                         default=Path(__file__).resolve().parent.parent / "spec/.lake/build/bin/mochi")
    opts = parser.parse_args()
    policy = load_policy(opts.policy)
    client = Client(opts.mochi, opts.root, opts.remote)
    if opts.command == "check":
        result = check(client, policy, opts.evidence, opts.change, opts.box_history)
        code = 0 if result["status"] == "passed" else 1
    else:
        if not NAME.fullmatch(opts.workspace):
            raise Refused("invalid workspace name")
        result = select(client, policy, opts.evidence, opts.workspace, opts.box_history)
        code = 0
    print(json.dumps(result, sort_keys=True))
    return code


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (Refused, OSError, ValueError, KeyError, TypeError) as error:
        print(f"validated snapshot: {error}", file=sys.stderr)
        sys.exit(4)
