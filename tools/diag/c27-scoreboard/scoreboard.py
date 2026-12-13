#!/usr/bin/env python3
"""C27-T: completed-command timings on a private Cove store and Git origin.

Never contacts production. SEED and GIT_SEED are read only. All writes, daemon
requests and Git pushes target OUT. Requires Linux /proc and GNU time. Run under
the fleet's shared heavy-test lock on a shared host. See coord/C27-T-scoreboard.md.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
from datetime import UTC, datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import socket
import subprocess
import threading
import time
from types import TracebackType


@dataclass(frozen=True)
class ProcessMemory:
    rss_kib: int
    hwm_kib: int


def process_memory(pid: int) -> ProcessMemory | None:
    """Read one live process; zombies have no resident memory."""
    try:
        status = Path(f"/proc/{pid}/status").read_text()
    except FileNotFoundError:
        return None
    fields = dict(line.split(":", 1) for line in status.splitlines())
    if "Z" in fields.get("State", ""):
        return None
    return ProcessMemory(
        int(fields.get("VmRSS", "0 kB").split()[0]),
        int(fields.get("VmHWM", "0 kB").split()[0]),
    )


def children(pid: int) -> set[int]:
    found: set[int] = set()
    try:
        for task in Path(f"/proc/{pid}/task").iterdir():
            try:
                found.update(map(int, (task / "children").read_text().split()))
            except FileNotFoundError:
                continue
    except FileNotFoundError:
        pass
    return found


@dataclass
class MemoryWindow:
    baseline_rss_kib: int = 0
    tree_peak_rss_kib: int = 0
    single_peak_rss_kib: int = 0
    process_hwm_kib: int = 0
    samples: int = 0


class DaemonSampler:
    """Sample only our daemon's process tree; RSS sum counts shared pages twice."""

    def __init__(self, pid: int) -> None:
        self.pid = pid
        self.lock = threading.Lock()
        self.stop = threading.Event()
        self.window = MemoryWindow()
        self.lifetime = MemoryWindow()
        self.current_rss_kib = 0
        self.thread = threading.Thread(target=self.sample, daemon=True)
        self.thread.start()

    def sample_once(self) -> None:
        pending = {self.pid}
        seen: set[int] = set()
        memories: list[ProcessMemory] = []
        while pending:
            pid = pending.pop()
            if pid in seen:
                continue
            seen.add(pid)
            memory = process_memory(pid)
            if memory is not None:
                memories.append(memory)
                pending.update(children(pid) - seen)
        total = sum(memory.rss_kib for memory in memories)
        single = max((memory.rss_kib for memory in memories), default=0)
        hwm = max((memory.hwm_kib for memory in memories), default=0)
        with self.lock:
            self.current_rss_kib = total
            for window in (self.window, self.lifetime):
                window.tree_peak_rss_kib = max(window.tree_peak_rss_kib, total)
                window.single_peak_rss_kib = max(window.single_peak_rss_kib, single)
                window.process_hwm_kib = max(window.process_hwm_kib, hwm)
                window.samples += 1

    def sample(self) -> None:
        while not self.stop.is_set():
            self.sample_once()
            self.stop.wait(0.01)

    def begin(self) -> None:
        self.sample_once()
        with self.lock:
            self.window = MemoryWindow(
                baseline_rss_kib=self.current_rss_kib,
            )
        self.sample_once()

    def end(self) -> dict[str, int]:
        self.sample_once()
        with self.lock:
            return asdict(self.window)

    def close(self) -> None:
        self.stop.set()
        self.thread.join()


def digest(path: Path) -> str:
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def files(root: Path) -> dict[str, str]:
    """Versioned checkout content, including dotfiles; exclude VCS metadata only."""
    result: dict[str, str] = {}
    for path in sorted(root.rglob("*")):
        relative = path.relative_to(root)
        if relative.parts[0] in {".git", ".mochi"}:
            continue
        if path.is_symlink():
            result[relative.as_posix()] = hashlib.sha256(
                os.fsencode(os.readlink(path))
            ).hexdigest()
        elif path.is_file():
            result[relative.as_posix()] = digest(path)
    return result


def copy_store(seed: Path, destination: Path) -> None:
    (destination / ".mochi").mkdir(parents=True, exist_ok=False)
    for name in ("objects", "log"):
        # Data copies, never source-workspace synchronization. No mutable hard links.
        subprocess.run(
            [
                "cp",
                "--reflink=auto",
                str(seed / ".mochi" / name),
                str(destination / ".mochi" / name),
            ],
            check=True,
        )
    kept = seed / ".mochi-flags"
    if kept.is_file():
        shutil.copyfile(kept, destination / ".mochi-flags")


@dataclass(frozen=True)
class Config:
    mochi: Path
    mochid: Path
    seed: Path
    git_seed: Path
    out: Path
    gnu_time: Path
    repeats: int
    timeout: float
    daemon_args: tuple[str, ...]
    warm_mirror: bool
    stage: str
    skip: frozenset[str]


class Recorder:
    def __init__(self, config: Config) -> None:
        self.config = config
        self.sampler: DaemonSampler | None = None
        self.rows: list[dict[str, object]] = []
        self.counter = 0
        self.env = dict(os.environ)
        # Private loopback authentication; never use the caller's production token.
        self.env.update(
            MOCHI_TOKEN="c27-scoreboard-local-only",
            MOCHI_NO_MIRROR="1",
            MOCHI_AUTO_UPGRADE="0",
            GIT_CONFIG_NOSYSTEM="1",
            GIT_CONFIG_GLOBAL="/dev/null",
            GIT_AUTHOR_NAME="C27 benchmark",
            GIT_AUTHOR_EMAIL="c27@example.invalid",
            GIT_COMMITTER_NAME="C27 benchmark",
            GIT_COMMITTER_EMAIL="c27@example.invalid",
            GIT_TERMINAL_PROMPT="0",
            GIT_EDITOR="true",
            GIT_SEQUENCE_EDITOR="true",
        )
        (config.out / "commands").mkdir()

    def run(
        self,
        operation: str,
        system: str,
        command: list[str],
        cwd: Path,
        *,
        phase: str = "measure",
        allowed: tuple[int, ...] = (0,),
        env: dict[str, str] | None = None,
        continue_on_failure: bool = False,
    ) -> Path:
        self.counter += 1
        prefix = (
            self.config.out / "commands" / f"{self.counter:03}-{system}-{operation}"
        )
        output, error, rss = (prefix.with_suffix(s) for s in (".out", ".err", ".rss"))
        if self.sampler is not None:
            self.sampler.begin()
        finished = threading.Event()
        timed_out = threading.Event()
        process_ref: list[subprocess.Popen[bytes]] = []

        def watchdog() -> None:
            if finished.wait(self.config.timeout):
                return
            timed_out.set()
            if process_ref:
                try:
                    os.killpg(process_ref[0].pid, signal.SIGTERM)
                    if not finished.wait(10):
                        os.killpg(process_ref[0].pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

        guard = threading.Thread(target=watchdog, daemon=True)
        guard.start()
        with output.open("wb") as stdout, error.open("wb") as stderr:
            started = time.perf_counter_ns()
            process = subprocess.Popen(
                [str(self.config.gnu_time), "-f", "%M", "-o", str(rss), "--", *command],
                cwd=cwd,
                env=self.env if env is None else env,
                stdout=stdout,
                stderr=stderr,
                start_new_session=True,
            )
            process_ref.append(process)
            # Blocking wait is essential for sub-millisecond work. wait(timeout)
            # uses a polling sleep and quantizes short commands to its backoff.
            code = process.wait()
            elapsed = (time.perf_counter_ns() - started) / 1_000_000_000
        finished.set()
        guard.join()
        daemon_memory = self.sampler.end() if self.sampler is not None else None
        # GNU time writes a diagnostic before %M on nonzero exits.
        rss_lines = rss.read_text().splitlines() if rss.exists() else []
        maximum = next(
            (int(line) for line in reversed(rss_lines) if line.isdecimal()), None
        )
        row: dict[str, object] = {
            "operation": operation,
            "system": system,
            "phase": phase,
            "command": command,
            "cwd": str(cwd),
            "wall_s": elapsed,
            "client_peak_kib": maximum,
            "returncode": code,
            "timed_out": timed_out.is_set(),
            "accepted_exit": code in allowed and not timed_out.is_set(),
            "stdout_bytes": output.stat().st_size,
            "stdout_sha256": digest(output),
            "stdout": str(output.relative_to(self.config.out)),
            "stderr": str(error.relative_to(self.config.out)),
            "daemon_memory": daemon_memory,
        }
        self.rows.append(row)
        self.save()
        print(
            f"{system:5} {operation:18} {phase:7} {elapsed:.6f}s "
            f"{maximum}KiB exit={code}",
            flush=True,
        )
        if (code not in allowed or timed_out.is_set()) and not continue_on_failure:
            raise RuntimeError(f"{system} {operation} failed; see {error} and {output}")
        return output

    def save(self) -> None:
        path = self.config.out / "samples.json"
        temporary = path.with_suffix(".tmp")
        temporary.write_text(json.dumps(self.rows, indent=2) + "\n")
        temporary.replace(path)


class Daemon:
    def __init__(self, recorder: Recorder, store: Path) -> None:
        self.recorder = recorder
        self.store = store
        self.process: subprocess.Popen[bytes] | None = None
        self.sampler: DaemonSampler | None = None
        with socket.socket() as probe:
            probe.bind(("127.0.0.1", 0))
            self.port = probe.getsockname()[1]
        self.url = f"http://127.0.0.1:{self.port}"

    def __enter__(self) -> Daemon:
        config = self.recorder.config
        token = config.out / "loopback.token"
        token.write_text("c27-scoreboard-local-only\n")
        token.chmod(0o600)
        journal = config.out / "daemon.log"
        started = time.perf_counter_ns()
        with journal.open("wb") as log:
            self.process = subprocess.Popen(
                [
                    str(config.mochid),
                    "serve",
                    "--port",
                    str(self.port),
                    "--token-file",
                    str(token),
                    *config.daemon_args,
                ],
                cwd=self.store,
                stdout=log,
                stderr=log,
                start_new_session=True,
            )
        self.sampler = DaemonSampler(self.process.pid)
        self.recorder.sampler = self.sampler
        try:
            while "ready on" not in journal.read_text(errors="replace"):
                if self.process.poll() is not None:
                    raise RuntimeError(f"daemon failed to boot; see {journal}")
                if (time.perf_counter_ns() - started) / 1e9 > config.timeout:
                    raise TimeoutError(f"daemon boot timeout; see {journal}")
                time.sleep(0.02)
        except BaseException:
            self.__exit__(None, None, None)
            raise
        (config.out / "boot.json").write_text(
            json.dumps(
                {
                    "wall_s": (time.perf_counter_ns() - started) / 1e9,
                    "memory": self.sampler.end(),
                    "url": self.url,
                    "ready": next(
                        line
                        for line in journal.read_text().splitlines()
                        if "ready on" in line
                    ),
                },
                indent=2,
            )
            + "\n"
        )
        return self

    def __exit__(
        self,
        kind: type[BaseException] | None,
        value: BaseException | None,
        traceback: TracebackType | None,
    ) -> None:
        if self.process is not None and self.process.poll() is None:
            os.killpg(self.process.pid, signal.SIGTERM)
            try:
                self.process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(self.process.pid, signal.SIGKILL)
                self.process.wait()
        if self.sampler is not None:
            self.sampler.close()
            (self.recorder.config.out / "daemon-peak.json").write_text(
                json.dumps(asdict(self.sampler.lifetime), indent=2) + "\n"
            )
        self.recorder.sampler = None


def verify_equal(left: Path, right: Path, label: str, checks: list[str]) -> None:
    a, b = files(left), files(right)
    different = sorted(
        path for path in a.keys() | b.keys() if a.get(path) != b.get(path)
    )
    if different:
        raise RuntimeError(f"{label}: differing checkout files: {different[:20]}")
    checks.append(f"{label}: {len(a)} files, identical SHA256")
    modes: list[str] = []
    for name in a:
        lp, rp = left / name, right / name
        lm = (
            "symlink"
            if lp.is_symlink()
            else ("executable" if lp.stat().st_mode & 0o111 else "regular")
        )
        rm = (
            "symlink"
            if rp.is_symlink()
            else ("executable" if rp.stat().st_mode & 0o111 else "regular")
        )
        if lm != rm:
            modes.append(f"{name}: {lm}/{rm}")
    if modes:
        checks.append(f"{label}: MODE MISMATCH ({len(modes)}): " + "; ".join(modes))


def exercise(
    config: Config, recorder: Recorder, daemon: Daemon, checks: list[str]
) -> list[str]:
    clients = config.out / "clients"
    clients.mkdir()
    m = str(config.mochi)
    g = "git"
    url = daemon.url
    cold_reads: dict[str, Path] = {}

    def mo(
        operation: str,
        args: list[str],
        *,
        phase: str = "measure",
        allowed: tuple[int, ...] = (0,),
        cwd: Path = clients,
    ) -> Path:
        return recorder.run(
            operation,
            "mochi",
            [m, *args, "--remote", url],
            cwd,
            phase=phase,
            allowed=allowed,
        )

    origin = config.out / "origin.git"
    recorder.run(
        "origin",
        "git",
        [g, "clone", "--bare", "--no-local", str(config.git_seed), str(origin)],
        clients,
        phase="setup",
    )
    git_base = clients / "git-base"
    recorder.run(
        "checkout",
        "git",
        [g, "clone", "--no-local", origin.as_uri(), str(git_base)],
        clients,
        phase="setup",
    )
    mo("workspace-base", ["workspace", "new", "base", "--base", "head"], phase="setup")
    base = clients / "ws/base"
    verify_equal(base, git_base, "initial Cove head", checks)
    if config.stage == "conflict":
        recorder.run(
            "conflict-merge",
            "git",
            [g, "merge", "--no-edit", "origin/side-b"],
            git_base,
            phase="setup",
            allowed=(1,),
        )
        return finish_conflicts(config, recorder, daemon, git_base, checks)

    # Use a real text file with history, not binary fonts. CLI outputs fully land
    # in regular files before wait() returns and before the monotonic end timestamp.
    read_file = "kitty/screen.c"
    for repetition in range(config.repeats if config.stage != "writes" else 0):
        mo("status", ["workspace", "status", "base"])
        recorder.run("status", "git", [g, "status", "--porcelain=v1"], git_base)
        for operation, mo_args, git_args in (
            ("log", ["log", "-n", "20"], ["log", "-n", "20", "--format=%h %an %s"]),
            ("show", ["show", read_file], ["show", f"HEAD:{read_file}"]),
            ("blame", ["blame", read_file], ["blame", read_file]),
            (
                "conflicts-clean",
                ["conflicts"],
                ["diff", "--name-only", "--diff-filter=U"],
            ),
        ):
            left = mo(operation, mo_args)
            right = recorder.run(operation, "git", [g, *git_args], git_base)
            if operation == "show" and left.read_bytes() != right.read_bytes():
                raise RuntimeError("show outputs differ")
            if operation in {"log", "blame"} and not left.stat().st_size:
                raise RuntimeError(f"{operation} produced no output")
            if operation in {"log", "show", "blame"}:
                cold_reads[operation] = left
            if operation == "log" and len(left.read_text().splitlines()) != len(
                right.read_text().splitlines()
            ):
                raise RuntimeError("log entry counts differ")
            if operation == "blame":
                source_lines = (git_base / read_file).read_text().split("\n")
                mochi_lines = [
                    line.partition(" | ")[2] for line in left.read_text().splitlines()
                ]
                if mochi_lines != source_lines:
                    raise RuntimeError("blame does not reproduce every source line")
                if len(right.read_text().splitlines()) != len(
                    (git_base / read_file).read_text().splitlines()
                ):
                    raise RuntimeError("Git blame line count differs")
        mo("workspace-new", ["workspace", "new", f"new{repetition}", "--base", "head"])
        git_worktree = clients / f"git-new{repetition}"
        recorder.run(
            "workspace-new",
            "git",
            [g, "worktree", "add", "--detach", str(git_worktree), "HEAD"],
            git_base,
        )
        verify_equal(
            clients / f"ws/new{repetition}",
            git_worktree,
            f"new workspace {repetition}",
            checks,
        )
        # Full store clone: no checkout on either side. --head is a distinct case.
        clone = clients / f"mochi-clone{repetition}"
        if "clone" not in config.skip:
            recorder.run("clone", "mochi", [m, "clone", url, str(clone)], clients)
            recorder.run(
                "clone",
                "git",
                [
                    g,
                    "clone",
                    "--bare",
                    "--no-local",
                    origin.as_uri(),
                    str(clients / f"git-clone{repetition}.git"),
                ],
                clients,
            )
            for name in ("objects", "log"):
                if digest(clone / ".mochi" / name) != digest(
                    daemon.store / ".mochi" / name
                ):
                    raise RuntimeError(f"clone {name} differs")
        elif "pull-clean" not in config.skip:
            copy_store(config.seed, clone)
        if "pull-clean" not in config.skip:
            recorder.run(
                "pull-clean", "mochi", [m, "pull", url], clone, continue_on_failure=True
            )
        recorder.run("pull-clean", "git", [g, "fetch", "origin"], git_base)

        head_clone = clients / f"mochi-head{repetition}"
        git_shallow = clients / f"git-shallow{repetition}"
        recorder.run(
            "clone-head", "mochi", [m, "clone", "--head", url, str(head_clone)], clients
        )
        recorder.run(
            "clone-head",
            "git",
            [
                g,
                "clone",
                "--depth",
                "1",
                "--no-local",
                origin.as_uri(),
                str(git_shallow),
            ],
            clients,
        )
        verify_equal(
            head_clone, git_shallow, f"head-only checkout {repetition}", checks
        )

    mirror_available = config.warm_mirror and config.stage != "writes"
    if mirror_available:
        mirror = config.out / "mirror"
        try:
            recorder.run(
                "mirror-sync",
                "mochi",
                [m, "mirror", str(mirror), "--remote", url],
                clients,
                phase="setup",
            )
        except RuntimeError:
            mirror_available = False
            checks.append(
                "MIRROR UNAVAILABLE: real sync failed; no mirror performance claim"
            )
    if mirror_available:
        local_env = dict(recorder.env)
        local_env.pop("MOCHI_NO_MIRROR", None)
        local_env["MOCHI_MIRROR"] = str(mirror)
        # The seed is pinned and has not been mutated. Respect the normal 60s
        # freshness window; no timestamp touching or freshness override.
        for _ in range(config.repeats):
            for operation, mo_args, git_args in (
                ("log", ["log", "-n", "20"], ["log", "-n", "20", "--format=%h %an %s"]),
                ("show", ["show", read_file], ["show", f"HEAD:{read_file}"]),
                ("blame", ["blame", read_file], ["blame", read_file]),
            ):
                left = recorder.run(
                    f"{operation}-mirror",
                    "mochi",
                    [m, *mo_args, "--remote", url],
                    clients,
                    env=local_env,
                )
                recorder.run(f"{operation}-mirror", "git", [g, *git_args], git_base)
                if left.read_bytes() != cold_reads[operation].read_bytes():
                    raise RuntimeError(
                        f"mirror {operation} differs from the daemon output"
                    )
        checks.append(
            "fresh mirror CLI log/show/blame bytes equal the daemon's outputs"
        )

    if config.stage == "reads":
        return checks
    if config.stage == "writes" or "clone" in config.skip:
        # Private benchmark data, never source-workspace synchronization.
        if not (clients / "mochi-clone0").exists():
            copy_store(config.seed, clients / "mochi-clone0")
        recorder.run(
            "clone-receiver",
            "git",
            [
                g,
                "clone",
                "--bare",
                "--no-local",
                origin.as_uri(),
                str(clients / "git-clone0.git"),
            ],
            clients,
            phase="setup",
        )

    # Independent non-overlapping edits. The timed landing includes snapshotting;
    # the Git comparator includes staging, commit, and the local transport push.
    mo("workspace-edit", ["workspace", "new", "edit", "--base", "head"], phase="setup")
    edit = clients / "ws/edit"
    text = "C27-T isolated benchmark\n"
    (edit / "C27-benchmark.txt").write_text(text)
    (git_base / "C27-benchmark.txt").write_text(text)
    mo(
        "land",
        [
            "land",
            "--agent",
            "c27-scoreboard",
            "--intent",
            "C27 benchmark delta",
            "edit",
        ],
    )
    recorder.run(
        "land",
        "git",
        [
            "sh",
            "-eu",
            "-c",
            'git add -- C27-benchmark.txt; git commit -qm "C27 benchmark delta"; git push origin HEAD',
        ],
        git_base,
    )
    # Pull the one-change delta into an already-cloned store / checked-out Git repo.
    clone = clients / "mochi-clone0"
    git_pull = clients / "git-pull"
    # Git clone0 is a bare clone of the exact pre-landing head.
    recorder.run(
        "pull-checkout",
        "git",
        [g, "clone", "--no-local", str(clients / "git-clone0.git"), str(git_pull)],
        clients,
        phase="setup",
    )
    recorder.run(
        "pull-origin",
        "git",
        [g, "remote", "set-url", "origin", origin.as_uri()],
        git_pull,
        phase="setup",
    )
    if "pull" not in config.skip:
        recorder.run("pull", "mochi", [m, "pull", url], clone, continue_on_failure=True)
        pulled = bool(recorder.rows[-1]["accepted_exit"])
    else:
        pulled = False
    recorder.run("pull", "git", [g, "fetch", "origin"], git_pull)
    if pulled:
        for name in ("objects", "log"):
            if digest(clone / ".mochi" / name) != digest(
                daemon.store / ".mochi" / name
            ):
                raise RuntimeError(f"pull {name} differs")
    elif "pull" not in config.skip:
        checks.append("PULL FAILED: no store equality or successful pull claim")
    # Refresh/rebase the old base with a local edit to another file. Git needs a
    # local commit for --rebase; its creation is setup, just as editing is setup.
    (base / "C27-local.txt").write_text("preserved local edit\n")
    (git_pull / "C27-local.txt").write_text("preserved local edit\n")
    recorder.run(
        "local-commit",
        "git",
        [
            "sh",
            "-eu",
            "-c",
            'git add -- C27-local.txt; git commit -qm "C27 local edit"',
        ],
        git_pull,
        phase="setup",
    )
    mo("refresh", ["refresh", "base"])
    recorder.run("refresh", "git", [g, "pull", "--rebase", "origin"], git_pull)
    verify_equal(base, git_pull, "refreshed local edit and remote delta", checks)

    # A real same-line conflict. Mochi accepts both concurrent changes, so create
    # two workspaces from the same base. Git records both branch commits then
    # exposes the conflict via merge. Conflict creation is outside the timer.
    mo("conflict-a", ["workspace", "new", "ca", "--base", "head"], phase="setup")
    mo("conflict-b", ["workspace", "new", "cb", "--base", "head"], phase="setup")
    (clients / "ws/ca/C27-benchmark.txt").write_text("side A\n")
    (clients / "ws/cb/C27-benchmark.txt").write_text("side B\n")
    mo("conflict-land-a", ["land", "--intent", "C27 side A", "ca"], phase="setup")
    mo(
        "conflict-land-b",
        ["land", "--intent", "C27 side B", "cb"],
        phase="setup",
        allowed=(3,),
    )
    recorder.run(
        "conflict-branches",
        "git",
        [
            "sh",
            "-eu",
            "-c",
            'git checkout -qb side-b; printf "side B\\n" > C27-benchmark.txt; git commit -qam "C27 side B"; '
            'git checkout -; printf "side A\\n" > C27-benchmark.txt; git commit -qam "C27 side A"',
        ],
        git_base,
        phase="setup",
    )
    recorder.run(
        "conflict-merge",
        "git",
        [g, "merge", "--no-edit", "side-b"],
        git_base,
        phase="setup",
        allowed=(1,),
    )
    return finish_conflicts(config, recorder, daemon, git_base, checks)


def finish_conflicts(
    config: Config,
    recorder: Recorder,
    daemon: Daemon,
    git_base: Path,
    checks: list[str],
) -> list[str]:
    clients = config.out / "clients"
    m, g, url = str(config.mochi), "git", daemon.url

    def mo(
        operation: str,
        args: list[str],
        *,
        phase: str = "measure",
        allowed: tuple[int, ...] = (0,),
    ) -> Path:
        return recorder.run(
            operation,
            "mochi",
            [m, *args, "--remote", url],
            clients,
            phase=phase,
            allowed=allowed,
        )

    # Land acknowledgement can precede publication of its derived read bundle.
    # Establish the actual open-conflict precondition before timing steady reads;
    # retain every visibility probe and its elapsed time as setup evidence.
    visibility_started = time.perf_counter()
    while True:
        probe = mo(
            "conflict-visible", ["conflicts", "--json"], phase="setup", allowed=(0, 4)
        )
        parsed = json.loads(probe.read_text())
        items = parsed if isinstance(parsed, list) else parsed["items"]
        if any(
            item.get("open") and item.get("path") == "C27-benchmark.txt"
            for item in items
        ):
            break
        if time.perf_counter() - visibility_started > config.timeout:
            raise TimeoutError("the prepared conflict never became visible")
        time.sleep(0.05)
    checks.append(
        f"open-conflict visibility precondition: {time.perf_counter() - visibility_started:.6f}s (outside command timing)"
    )
    for _ in range(config.repeats):
        mo("conflicts", ["conflicts"], allowed=(4,))
        recorder.run(
            "conflicts", "git", [g, "diff", "--name-only", "--diff-filter=U"], git_base
        )
    conflict_json = mo(
        "conflict-ids", ["conflicts", "--json"], phase="setup", allowed=(4,)
    )
    parsed = json.loads(conflict_json.read_text())
    items = parsed if isinstance(parsed, list) else parsed["items"]
    ids = [
        item["id"]
        for item in items
        if item.get("open")
        and (item.get("path") == "C27-benchmark.txt" or item.get("workspace") == "cb")
    ]
    if not ids or not any(item.startswith("F") for item in ids):
        raise RuntimeError("failed to create a real file conflict")
    mo(
        "resolve-workspace",
        ["workspace", "new", "res", "--base", "head"],
        phase="setup",
    )
    resolved = clients / "ws/res"
    (resolved / "C27-benchmark.txt").write_text("resolved A and B\n")
    (git_base / "C27-benchmark.txt").write_text("resolved A and B\n")
    mo("resolve", ["resolve", *ids, "--workspace", "res"])
    recorder.run(
        "resolve",
        "git",
        [
            "sh",
            "-eu",
            "-c",
            'git add -- C27-benchmark.txt; git commit -qm "C27 resolve"; git push origin HEAD',
        ],
        git_base,
    )
    verify_equal(resolved, git_base, "resolved content", checks)
    closed_started = time.perf_counter()
    while True:
        final_items = mo(
            "resolved-items", ["conflicts", "--json"], phase="setup", allowed=(0, 4)
        )
        final_parsed = json.loads(final_items.read_text())
        final_list = (
            final_parsed if isinstance(final_parsed, list) else final_parsed["items"]
        )
        if not any(item.get("open") for item in final_list):
            break
        if time.perf_counter() - closed_started > config.timeout:
            raise TimeoutError("the resolution never became visible")
        time.sleep(0.05)
    checks.append(
        f"closed-conflict visibility postcondition: {time.perf_counter() - closed_started:.6f}s (outside command timing)"
    )
    checks.append(
        "same-line conflict created in both systems, listed, resolved, no open items"
    )
    return checks


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("mochi", "mochid", "seed", "git-seed", "out", "gnu-time"):
        parser.add_argument(f"--{option}", type=Path, required=True)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--timeout", type=float, default=1900)
    parser.add_argument("--daemon-arg", action="append", default=[])
    parser.add_argument(
        "--stage", choices=("all", "reads", "writes", "conflict"), default="all"
    )
    parser.add_argument(
        "--skip",
        action="append",
        default=[],
        choices=("clone", "pull", "pull-clean"),
        help="omit already-recorded expensive cases when resuming on an independent copy",
    )
    parser.add_argument(
        "--warm-mirror",
        action="store_true",
        help="also time CLI dispatch to an adjacent, prebuilt mread after a real mirror sync",
    )
    options = parser.parse_args()
    if options.repeats < 1 or options.timeout <= 0:
        parser.error("repeats and timeout must be positive")
    config = Config(
        options.mochi.resolve(strict=True),
        options.mochid.resolve(strict=True),
        options.seed.resolve(strict=True),
        options.git_seed.resolve(strict=True),
        options.out.resolve(),
        options.gnu_time.resolve(strict=True),
        options.repeats,
        options.timeout,
        tuple(options.daemon_arg),
        options.warm_mirror,
        options.stage,
        frozenset(options.skip),
    )
    if config.warm_mirror and not config.mochi.with_name("mread").is_file():
        parser.error("--warm-mirror needs mread beside the selected mochi binary")
    if config.out.is_relative_to(config.seed) or config.out.is_relative_to(
        config.git_seed
    ):
        parser.error("OUT must be outside both read-only seeds")
    config.out.mkdir(parents=True, exist_ok=False)
    before = {
        name: digest(config.seed / ".mochi" / name) for name in ("objects", "log")
    }
    (config.out / "identity.json").write_text(
        json.dumps(
            {
                "mochi_sha256": digest(config.mochi),
                "mochid_sha256": digest(config.mochid),
                "seed_sha256": before,
                "seed_bytes": {
                    name: (config.seed / ".mochi" / name).stat().st_size
                    for name in before
                },
                "daemon_args": config.daemon_args,
                "stage": config.stage,
                "skip": sorted(config.skip),
                "warm_mirror": config.warm_mirror,
                "mread_sha256": digest(config.mochi.with_name("mread"))
                if config.warm_mirror
                else None,
                "started_utc": datetime.now(UTC).isoformat(),
                "repeats": config.repeats,
                "clock": "perf_counter_ns around GNU time subprocess, wait for exit, stdout regular file",
                "git_version": subprocess.check_output(
                    ["git", "--version"], text=True
                ).strip(),
                "git_head": subprocess.check_output(
                    ["git", "--git-dir", str(config.git_seed), "rev-parse", "HEAD"],
                    text=True,
                ).strip(),
                "host": dict(
                    zip(
                        ("system", "node", "release", "version", "machine"),
                        os.uname(),
                        strict=True,
                    )
                ),
            },
            indent=2,
        )
        + "\n"
    )
    copy_store(config.seed, config.out / "store")
    recorder = Recorder(config)
    try:
        if not (config.out / "store/.mochi-flags").exists():
            recorder.run(
                "flags-table",
                "mochi",
                [str(config.mochid), "flags-table"],
                config.out / "store",
                phase="setup",
            )
        with Daemon(recorder, config.out / "store") as daemon:
            checks: list[str] = []
            try:
                exercise(config, recorder, daemon, checks)
            finally:
                (config.out / "checks.json").write_text(
                    json.dumps(checks, indent=2) + "\n"
                )
    finally:
        after = {name: digest(config.seed / ".mochi" / name) for name in before}
        (config.out / "seed-unchanged.json").write_text(
            json.dumps(
                {"before": before, "after": after, "unchanged": before == after},
                indent=2,
            )
            + "\n"
        )
        if after != before:
            raise RuntimeError("read-only seed changed")


if __name__ == "__main__":
    main()
