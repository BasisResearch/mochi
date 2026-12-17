#!/usr/bin/env python3
"""Property-based tester of the real `mochi` CLI against a local `mochid`.

What it is for: the bugs C27-R-bug-audit catalogued live where no theorem
reaches -- the trusted shell (lock files, appends to disk) and replies that
disagree with their own effects.  This harness drives the real binaries on a
throwaway store, generates random multi-user workflows, injects faults, and
after *every* step checks four properties:

  P1 store-loads      the server's store, and every clone, still load.
  P2 reply=effect     what a reply says it landed, wrote, flagged or refused
                      really happened, and a refusal changed nothing.
  P3 no-lost-bytes    every line a user submitted is on main, in their
                      workspace, or in a conflict side.
  P4 clone-prefix     every full clone's store is a byte-prefix of the
                      server's.

Each step is one `mochi` process run under
  systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0
and faults kill only by the PID of that process.

Usage:
  mochifuzz.py run    --seed N [--steps K] [--users 2..4] [--faults 0|1]
  mochifuzz.py replay TRACE.json
  mochifuzz.py shrink TRACE.json [--out MIN.json]
  mochifuzz.py sweep  --from A --to B [--steps K]   (seeds A..B, stops on a hit)
"""

from __future__ import annotations

import argparse
import json
import os
import random
import re
import shlex
import shutil
import signal
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCOPE = [
    "systemd-run", "--user", "--scope",
    "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0", "--quiet", "--",
]
TOKEN = "fuzztok"
# The second project's marker: present in its store and nowhere else, so any leak
# between the two projects is a substring search rather than an inference.
P2_MARK = b"PROJECT-TWO-ONLY-MARK"
P1_MARK = b"TOK-fixture-project-one"
# `mochi log` lists the 20 most recent changes unless asked for more; every check here
# that asks "is this change in the log" must ask for the whole log.
LOG_ALL = "1000000"


# Ports this harness must never take, whatever the kernel offers: production's mochi,
# cove and kensa daemons. Asking the kernel for port 0 gives an ephemeral port far above
# these, but the harness runs on the box now and the rule is not conditional.
RESERVED_PORTS = {7878, 7879, 7880}


def free_port() -> int:
    """A port nobody is listening on right now (several runs share the machine)."""
    import socket
    for _ in range(50):
        with socket.socket() as sk:
            sk.bind(("127.0.0.1", 0))
            port = sk.getsockname()[1]
        if port not in RESERVED_PORTS:
            return port
    raise RuntimeError("no free port outside the reserved set")


def dec(b: bytes) -> str:
    """Command output is not always text: round-trip arbitrary bytes."""
    return b.decode("utf8", "surrogateescape")


def enc(s: str) -> bytes:
    return s.encode("utf8", "surrogateescape")

# Exit codes (spec/Mochi/Impl/Agent/Cli.lean).
EXIT_OK, EXIT_FAILED, EXIT_USAGE, EXIT_FLAGGED, EXIT_OPEN, EXIT_UNRESOLVED = 0, 1, 2, 3, 4, 5
# A reply that did not refuse: it is allowed to have changed the store.
APPLIED = (EXIT_OK, EXIT_FLAGGED)

LONGNAME = "L" * 180 + ".txt"
PATHS = [
    "f.txt", "g.txt", "d/h.txt", "README.md", "bin.dat", "empty.txt", "d/e/deep.txt",
    # the awkward ones: non-ASCII, an emoji, a space, a name that collides with the
    # conflict-side spelling NAME~F<inode>, a 184-byte name, and a deep path
    "h\u00e9llo.txt", "\u65e5\u672c\u8a9e/\u30d5\u30a1\u30a4\u30eb.txt",
    "emoji-\U0001f3b2.txt", "with space.txt", "f.txt~F1", LONGNAME,
    "a/b/c/d/e/f/g/deep.txt",
]
# `D.lean` carries the `sorry`s that make `mochi obligations` non-empty, and is only
# in the fixture under --obligations.  With it present, Mochi.Remote.TextGate refuses
# EVERY land and resolve over --remote (it checks `inp.files`, the whole workspace,
# not the change's files), so a sweep carrying it exercises no landing at all --
# measured the hard way: 160 seeds and 1,048 land attempts, every one refused.
OBL_PATH = "D.lean"
TEXT_PATHS = [p for p in PATHS if p != "bin.dat"]
# only these get edited as plain text lines; D.lean is managed by the sorry edits
EDIT_PATHS = [p for p in PATHS if p != OBL_PATH]
EDIT_TEXT_PATHS = [p for p in TEXT_PATHS if p != OBL_PATH]
# Most edits are drawn from a small hot set.  Spreading edits evenly over every
# path is what a naive generator does and it is a trap: with 17 paths and 3 users
# two agents almost never touch the same file, so conflicts, stale flags and the
# byte-loss shapes stop happening.  Measured: widening the path set from 7 to 17
# took the refused-refresh finding from 31 hits in 14,670 steps to 0 in 9,600.
HOT_PATHS = ["f.txt", "g.txt", "d/h.txt", "empty.txt"]
HOT_TEXT_PATHS = [p for p in HOT_PATHS if p != "bin.dat"]


def pick_path(rng: random.Random, pool: list[str], hot: list[str]) -> str:
    """Three edits in four land on the hot set, so collisions stay likely."""
    h = [p for p in hot if p in pool]
    return rng.choice(h) if (h and rng.random() < 0.75) else rng.choice(pool)
STORE_FILES = ["objects", "log"]


# --------------------------------------------------------------------------
# running commands
# --------------------------------------------------------------------------

@dataclass
class Res:
    label: str
    argv: list[str]
    cwd: str
    rc: int
    out: str
    err: str
    secs: float
    killed: bool = False

    @property
    def text(self) -> str:
        return self.out + self.err

    def jsonreply(self):
        """The last JSON object on stdout, or None."""
        for line in reversed(self.out.splitlines()):
            line = line.strip()
            if line.startswith("{") and line.endswith("}"):
                try:
                    return json.loads(line)
                except Exception:
                    return None
        return None


class Violation(Exception):
    def __init__(self, prop: str, detail: str, extra: dict | None = None):
        super().__init__(f"[{prop}] {detail}")
        self.prop = prop
        self.detail = detail
        self.extra = extra or {}


def _scoped(argv: list[str], pidfile: Path | None, fsize: int | None) -> list[str]:
    inner = ""
    if pidfile is not None:
        inner += f"echo $$ > {shlex.quote(str(pidfile))}; "
    if fsize is not None:
        inner += f"ulimit -f {fsize}; "
    inner += "exec " + " ".join(shlex.quote(a) for a in argv)
    return SCOPE + ["bash", "-c", inner]


class Shell:
    """Every client step, under the scope, with its output kept."""

    def __init__(self, logdir: Path, env: dict, timeout: int = 180):
        self.logdir = logdir
        self.env = env
        self.timeout = timeout
        self.n = 0
        self.tail: list[Res] = []

    def run(self, label, argv, cwd, timeout=None, fsize=None) -> Res:
        # A land on a 400-change store can exceed three minutes on a loaded box, which
        # showed up as a HARNESS timeout rather than a finding; the limit now scales
        # with the fixture instead of being a flat 180 s.
        timeout = timeout or self.timeout
        self.n += 1
        t0 = time.time()
        cmd = _scoped(argv, None, fsize)
        try:
            p = subprocess.run(cmd, cwd=str(cwd), capture_output=True,
                               timeout=timeout, env=self.env)
            rc, out, err = p.returncode, dec(p.stdout), dec(p.stderr)
        except subprocess.TimeoutExpired as e:
            rc, out, err = 124, dec(e.stdout or b""), "TIMEOUT"
        r = Res(label, argv, str(cwd), rc, out, err, time.time() - t0)
        self.tail.append(r)
        self.tail = self.tail[-40:]
        return r

    def run_and_kill(self, label, argv, cwd, after: float, timeout=180) -> Res:
        """Start the step, then SIGKILL it by its own PID after `after` seconds."""
        self.n += 1
        pidfile = self.logdir / f"pid.{self.n}"
        if pidfile.exists():
            pidfile.unlink()
        t0 = time.time()
        p = subprocess.Popen(_scoped(argv, pidfile, None), cwd=str(cwd),
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             env=self.env)
        pid = None
        deadline = time.time() + after
        while time.time() < deadline:
            if pidfile.exists():
                try:
                    pid = int(pidfile.read_text().strip())
                    break
                except Exception:
                    pass
            time.sleep(0.005)
        killed = False
        if pid is not None:
            time.sleep(max(0.0, deadline - time.time()))
            try:
                os.kill(pid, signal.SIGKILL)   # by PID, never by name
                killed = True
            except ProcessLookupError:
                pass                            # it finished first
        try:
            out, err = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            p.kill()
            out, err = p.communicate()
        r = Res(label, argv, str(cwd), p.returncode, dec(out or b""), dec(err or b""),
                time.time() - t0, killed=killed)
        self.tail.append(r)
        self.tail = self.tail[-40:]
        return r


# --------------------------------------------------------------------------
# the model: what we believe about users, workspaces and submitted bytes
# --------------------------------------------------------------------------

@dataclass
class Ws:
    name: str
    user: int
    submitted: bool = False
    # tokens this workspace deliberately removed since its last landing
    pending_removals: set[str] = field(default_factory=set)


@dataclass
class User:
    idx: int
    name: str
    dir: Path
    kind: str                      # full | head | ckpt | bare
    cloned: bool = False
    workspaces: dict[str, Ws] = field(default_factory=dict)
    p2_workspaces: list[str] = field(default_factory=list)


@dataclass
class AtRisk:
    token: str
    user: str
    ws: str
    path: str
    step: int
    note: str


# --------------------------------------------------------------------------
# the world
# --------------------------------------------------------------------------

class World:
    def __init__(self, cfg):
        self.cfg = cfg
        self.root = Path(cfg.outdir)
        self.server = self.root / "server"
        self.probe = self.root / "probe"
        self.logs = self.root / "logs"
        self.port = cfg.port
        self.url = f"http://127.0.0.1:{self.port}"
        self.mochi = str(Path(cfg.mochi).resolve())
        self.mochid = str(Path(cfg.mochid).resolve())
        # A SECOND PROJECT, served by its own daemon from its own store, the way the
        # box runs `cove` beside `mochi` (docs/mochid.md, Projects). Its fixture
        # carries a marker token no other store has, so leakage either way is a
        # grep. P7 is that nothing done to one project reaches the other's store.
        self.server2 = self.root / "server2"
        self.port2 = 0
        self.url2 = ""
        self.daemon2: subprocess.Popen | None = None
        self.p2_changes = 0
        self.daemon: subprocess.Popen | None = None
        self.daemon_pid: int | None = None
        self.acked: dict[int, str] = {}          # change id -> what acknowledged it
        self.users: list[User] = []
        self.at_risk: dict[str, AtRisk] = {}
        self.retired: set[str] = set()
        self.step = 0
        self.history: list[dict] = []
        self.notes: list[str] = []
        self.allowed: list[dict] = []
        self.check_daemon = True
        self.cover: dict[str, int] = {}
        # paths a churn op has replaced the file at: a later loss at one of them is
        # the known family (C27-R-refresh-drops-edit-recreated) however it is reached,
        # so the report says so instead of looking like a new mechanism
        self.churned: set[str] = set()
        # Set once a cross-project landing has replaced project two's main with
        # project one's tree (C27-R-cross-project-land). After that, project two
        # legitimately does NOT hold its own files, so the content assertions below
        # would cascade false alarms off a bug that is already filed; the
        # byte-identity and marker checks still run, because they are about leakage
        # rather than content.
        self.p2_contaminated = False
        # 'del' / 'new' per path, from the actual file-system effect. A path with a
        # 'new' after a 'del' was RE-CREATED, which is the open family; a path whose
        # last event is 'del' was only REMOVED, which 1335 fixed -- so a loss there is
        # a regression and must stay red, never allowed through with the open one.
        self.path_events: dict[str, list[str]] = {}
        self.probe_log: Res | None = None
        env = dict(os.environ)
        env["MOCHI_TOKEN"] = TOKEN
        env["MOCHI_AUTO_UPGRADE"] = "0"
        env["MOCHI_CACHE"] = str(self.root / "cache")
        # 180 s is plenty on the small fixture; a seeded store needs more, and the
        # Cove-sized one more still
        slow = max(getattr(cfg, "seed_changes", 0) // 100, 0) * 120
        self.sh = Shell(self.logs, env,
                        timeout=180 + slow + (600 if getattr(cfg, "p2_seed", None) else 0))

    # ---- setup ----------------------------------------------------------
    def build(self, users: int, seedpaths: dict[str, bytes]):
        if self.root.exists():
            shutil.rmtree(self.root)
        for d in (self.root, self.logs, self.server / "src", self.root / "bin"):
            d.mkdir(parents=True, exist_ok=True)
        # Pin the binaries INTO the run. A sweep that reads spec/.lake/build/bin
        # directly breaks the moment someone runs `lake build` in the same workspace:
        # it cost a P6-forge-http "failure" whose real cause was rc=127, the binary
        # missing for the seconds lake took to relink it. Each run now tests the bytes
        # it started with, and says which.
        for name in ("mochi", "mochid"):
            src = Path(getattr(self, name))
            dst = self.root / "bin" / name
            shutil.copy2(src, dst)
            setattr(self, name, str(dst))
        (self.root / "token").write_text(TOKEN + "\n")
        if getattr(self.cfg, "obligations", False):
            seedpaths = dict(seedpaths)
            seedpaths[OBL_PATH] = obligation_file()
        for p, b in seedpaths.items():
            f = self.server / "src" / p
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(b)
        r = self.sh.run("init", [self.mochi, "init"], self.server)
        self._must(r, "init")
        # The fixture's D.lean carries the `sorry`s that make `mochi obligations`
        # non-empty, so its landings carry sorry text: the local text gate is off
        # for this store (docs/no-sorry-text-gate.md). The served daemon refuses
        # them whatever this says, which is what
        # tools/fuzz/regress/textgate_local_vs_remote.sh reports.
        (self.server / ".mochi").mkdir(parents=True, exist_ok=True)
        (self.server / ".mochi" / "textgate").write_bytes(b"gate off\n")
        r = self.sh.run("seed", [self.mochi, "snapshot", "--agent", "setup", "src"], self.server)
        self._must(r, "seed snapshot")
        shutil.rmtree(self.server / "src")
        seed_more_changes(self, getattr(self.cfg, "seed_changes", 0), seedpaths)
        self.check_fixture(seedpaths)
        self.start_daemon()
        if getattr(self.cfg, "projects", False):
            self.build_project2()
        kinds = ["full", "bare", "full", "head"]
        for i in range(users):
            u = User(i, f"u{i + 1}", self.root / f"u{i + 1}", kinds[i % len(kinds)])
            u.dir.mkdir(parents=True, exist_ok=True)
            self.users.append(u)

    def build_project2(self):
        """The second project's store and daemon.

        With --p2-seed it is a copy of a real store -- the imported Cove project, 123
        changes and 1,295 files including a 184-byte name, a symlink-turned-file and a
        deep kitty tree -- so the workload runs against the content Kiran's work
        actually lands on. Otherwise it is a small marked fixture."""
        seed = getattr(self.cfg, "p2_seed", None)
        if seed:
            src = Path(seed) / ".mochi"
            if not src.is_dir():
                raise RuntimeError(f"--p2-seed {seed} has no .mochi")
            self.server2.mkdir(parents=True, exist_ok=True)
            subprocess.run(["cp", "-a", "--reflink=auto", str(src),
                            str(self.server2 / ".mochi")], check=True)
            for junk in ("remote", "remote.disabled", "lock"):
                j = self.server2 / ".mochi" / junk
                if j.exists():
                    j.unlink()
            r = self.sh.run("p2-seeded-log", [self.mochi, "log", "-n", LOG_ALL],
                            self.server2)
            self._must(r, f"the seeded project-two store does not load ({seed})")
            self.p2_changes = len([x for x in r.out.splitlines() if x.strip()])
            self.start_daemon2()
            return
        (self.server2 / "src").mkdir(parents=True, exist_ok=True)
        (self.server2 / "src" / "p2only.txt").write_bytes(P2_MARK + b"\n")
        (self.server2 / "src" / "shared-name.txt").write_bytes(
            b"project two's copy " + P2_MARK + b"\n")
        r = self.sh.run("p2-init", [self.mochi, "init"], self.server2)
        self._must(r, "project 2 init")
        r = self.sh.run("p2-seed", [self.mochi, "snapshot", "--agent", "setup", "src"],
                        self.server2)
        self._must(r, "project 2 seed")
        shutil.rmtree(self.server2 / "src")
        self.start_daemon2()

    def start_daemon2(self):
        self.port2 = free_port()
        self.url2 = f"http://127.0.0.1:{self.port2}"
        log = open(self.logs / "mochid2.log", "ab")
        # The box serves the cove project with --hot (tools/site/mochid/mochid-project,
        # C27-R-cove-history-memory): a seeded project two stands in for cove, so it
        # gets the same flags, or the arm measures a configuration production left
        # behind in 1531.
        flags = ["--hot"] if getattr(self.cfg, "p2_seed", None) else []
        self.daemon2 = subprocess.Popen(
            SCOPE + [self.mochid, "serve", "--port", str(self.port2),
                     "--token-file", str(self.root / "token")] + flags,
            cwd=str(self.server2), stdout=log, stderr=log, env=self.sh.env)
        for _ in range(400):
            try:
                import urllib.request
                urllib.request.urlopen(f"{self.url2}/api", timeout=1).read()
                return
            except Exception:
                if self.daemon2.poll() is not None:
                    raise RuntimeError("the second project's mochid exited at startup")
                time.sleep(0.05)
        raise RuntimeError("the second project's mochid never became ready")

    def check_fixture(self, seedpaths: dict[str, bytes]):
        """A harness self-check: main really holds the fixture the run was built
        from. Two sweeps were green before this existed because the fixture had
        stopped being the fixture -- once refused away by the Lean text gate, once
        replaced by the bigger-store seeding."""
        r = self.sh.run("fixture-ls", [self.mochi, "show"], self.server)
        if r.rc != 0:
            raise RuntimeError(f"the seeded store does not show its files: {r.text[:800]}")
        got = {q.strip() for q in r.out.splitlines() if q.strip()}
        missing = sorted(set(seedpaths) - got)
        if missing:
            raise RuntimeError(
                f"the fixture is not on main after setup: {len(missing)} path(s) "
                f"missing, first {missing[:5]}")

    def binary_sha(self) -> dict[str, str]:
        import hashlib
        out = {}
        for name in ("mochi", "mochid"):
            f = Path(getattr(self, name))
            if f.is_file():
                out[name] = hashlib.sha256(f.read_bytes()).hexdigest()
        return out

    def _must(self, r: Res, what: str):
        if r.rc != 0:
            raise RuntimeError(f"setup failed: {what}: rc={r.rc}\n{r.text[:2000]}")

    def start_daemon(self):
        log = open(self.logs / "mochid.log", "ab")
        pidfile = self.logs / "mochid.pid"
        if pidfile.exists():
            pidfile.unlink()
        self.daemon = subprocess.Popen(
            _scoped([self.mochid, "serve", "--port", str(self.port),
                     "--token-file", str(self.root / "token")], pidfile, None),
            cwd=str(self.server), stdout=log, stderr=log, env=self.sh.env)
        self.daemon_pid = None
        for _ in range(400):
            if pidfile.exists():
                try:
                    self.daemon_pid = int(pidfile.read_text().strip())
                    break
                except Exception:
                    pass
            time.sleep(0.005)
        for _ in range(400):
            try:
                import urllib.request
                urllib.request.urlopen(f"{self.url}/api", timeout=1).read()
                return
            except Exception:
                if self.daemon.poll() is not None:
                    tail = (self.logs / "mochid.log").read_text()[-800:]
                    raise RuntimeError(f"mochid exited at startup: {tail}")
                time.sleep(0.05)
        raise RuntimeError("mochid never became ready")

    def rebind(self):
        """Take a new port (the old one may now be in use) and start again."""
        self.port = free_port()
        self.url = f"http://127.0.0.1:{self.port}"
        self.start_daemon()

    def stop_daemon2(self):
        if self.daemon2 and self.daemon2.poll() is None:
            self.daemon2.terminate()
            try:
                self.daemon2.wait(timeout=10)
            except subprocess.TimeoutExpired:
                self.daemon2.kill()
        self.daemon2 = None

    def stop_daemon(self):
        if self.daemon and self.daemon.poll() is None:
            self.daemon.terminate()
            try:
                self.daemon.wait(timeout=10)
            except subprocess.TimeoutExpired:
                self.daemon.kill()
        self.daemon = None

    # ---- store bytes -----------------------------------------------------
    def store_bytes(self, d: Path) -> dict[str, bytes]:
        out = {}
        for f in STORE_FILES + ["events.jsonl", "head"]:
            p = d / ".mochi" / f
            out[f] = p.read_bytes() if p.exists() else b"\0ABSENT"
        return out

    def server_sig(self) -> dict[str, bytes]:
        return self.store_bytes(self.server)

    # ---- main's content, read from a copy of the server's store ----------
    def snap_probe(self) -> Res:
        """A private copy of the server's store, and its `mochi log` (P1 and P5)."""
        if self.probe.exists():
            shutil.rmtree(self.probe)
        self.probe.mkdir(parents=True)
        subprocess.run(["cp", "-a", "--reflink=auto", str(self.server / ".mochi"),
                        str(self.probe / ".mochi")], check=True)
        for junk in ("remote", "remote.disabled", "lock"):
            p = self.probe / ".mochi" / junk
            if p.exists():
                p.unlink()
        # `-n`: since the log-parity change (C27-R-log-parity) the local `mochi log`
        # is the remote one, which lists only the most recent 20 by default. P5 asks
        # whether a change is still in the log at all, so it must ask for all of it --
        # without this the check calls every change below the 20 most recent "lost".
        self.probe_log = self.sh.run("probe-log", [self.mochi, "log", "-n", LOG_ALL],
                                     self.probe)
        return self.probe_log

    def main_files(self) -> tuple[dict[str, bytes], Res]:
        """`mochi show` of every file on main, from that copy. Costs one process
        per file, so it is only taken when a token has to be looked for."""
        rlog = getattr(self, "probe_log", None) or self.snap_probe()
        files: dict[str, bytes] = {}
        rls = self.sh.run("probe-ls", [self.mochi, "show"], self.probe)
        if rls.rc == 0:
            for line in rls.out.splitlines():
                p = line.strip()
                if not p:
                    continue
                rf = self.sh.run("probe-show", [self.mochi, "show", p], self.probe)
                if rf.rc == 0:
                    files[p] = enc(rf.out)
        return files, rlog

    # ---- where submitted bytes may legitimately be --------------------
    def haystacks(self) -> list[tuple[str, bytes]]:
        hay: list[tuple[str, bytes]] = []
        # The DROPPED-EDIT QUEUE is a legitimate home for bytes, and the fourth place
        # P3 has to look. When a landing removes or re-creates a path without seeing
        # another change's edits to it, those edits land in the store and `mochi
        # conflicts` prints them as an open item -- "F38 dropped edits: ... lines
        # change 16 added: + TOK-...", with instructions to put them back. They are
        # neither on main nor in any workspace, so without this the property calls
        # them lost: it did exactly that twice on head 1521 before this was added.
        rc = self.sh.run("probe-conflicts", [self.mochi, "conflicts", "--all"],
                         self.probe)
        if rc.rc in (0, 4):
            hay.append(("dropped-edit queue (mochi conflicts)", enc(rc.out)))
        mains, _ = self.main_files()
        for p, b in mains.items():
            hay.append((f"main:{p}", b))
        for u in self.users:
            wsroot = u.dir / "ws"
            if not wsroot.is_dir():
                continue
            for f in wsroot.rglob("*"):
                if f.is_file():
                    try:
                        hay.append((f"{u.name}:{f.relative_to(u.dir)}", f.read_bytes()))
                    except OSError:
                        pass
        return hay

    # ---- bookkeeping ------------------------------------------------------
    def submit(self, ws: Ws, path_tokens: dict[str, set[str]], note: str):
        for p, toks in path_tokens.items():
            for t in toks:
                if t in self.retired:
                    continue
                self.at_risk.setdefault(t, AtRisk(t, self.users[ws.user].name, ws.name,
                                                  p, self.step, note))

    def mark_path(self, path: str, before: bool, after: bool):
        if before and not after:
            self.path_events.setdefault(path, []).append("del")
        elif after and not before:
            self.path_events.setdefault(path, []).append("new")

    def recreated(self, path: str) -> bool:
        ev = self.path_events.get(path, [])
        return "del" in ev and "new" in ev[ev.index("del"):]

    def removed_only(self, path: str) -> bool:
        ev = self.path_events.get(path, [])
        return bool(ev) and ev[-1] == "del"

    def bump(self, what: str, n: int = 1):
        self.cover[what] = self.cover.get(what, 0) + n

    def retire(self, tokens: set[str], why: str):
        for t in tokens:
            self.retired.add(t)
            self.at_risk.pop(t, None)
            self.notes.append(f"step {self.step}: retired {t} ({why})")


# --------------------------------------------------------------------------
# workspace file helpers
# --------------------------------------------------------------------------

def ws_dir(w: World, u: User, ws: str) -> Path:
    return u.dir / "ws" / ws


def ws_files(d: Path) -> dict[str, bytes]:
    out = {}
    if not d.is_dir():
        return out
    for f in d.rglob("*"):
        if f.is_file() and ".mochi" not in f.relative_to(d).parts:
            out[str(f.relative_to(d))] = f.read_bytes()
    return out


TOKRE = __import__("re").compile(rb"TOK-[A-Za-z0-9]+-s[0-9]+-(?:n[0-9]+|res)")


def tokens_in(b: bytes) -> set[str]:
    """Tokens have one exact shape, so they can be found inside binary files too."""
    return {m.group(0).decode("ascii") for m in TOKRE.finditer(b)}


def path_tokens(d: Path) -> dict[str, set[str]]:
    return {p: tokens_in(b) for p, b in ws_files(d).items()}


def all_tokens(d: Path) -> set[str]:
    s: set[str] = set()
    for toks in path_tokens(d).values():
        s |= toks
    return s


# --------------------------------------------------------------------------
# the checks
# --------------------------------------------------------------------------

def check_store_loads(w: World):
    """P1: the server's store, and every clone's, still load."""
    rlog = w.snap_probe()
    if rlog.rc != 0:
        raise Violation("P1-store-loads",
                        f"the server's store no longer loads: `mochi log` rc={rlog.rc}",
                        {"out": rlog.out[-4000:], "err": rlog.err[-4000:]})
    # the daemon still answers at all (its own probe, after a step that could
    # have knocked it over)
    if w.check_daemon:
        r = w.sh.run("alive", [w.mochi, "conflicts", "--json", "--remote", w.url],
                     w.users[0].dir)
        if "did not answer" in r.text or "could not be reached" in r.text:
            raise Violation("P1-store-loads", "mochid stopped answering",
                            {"out": r.out[-4000:], "err": r.err[-4000:]})
    for u in w.users:
        if not (u.dir / ".mochi").is_dir():
            continue
        rl = w.sh.run(f"clone-log-{u.name}", [w.mochi, "log"], u.dir)
        if rl.rc != 0:
            raise Violation("P1-store-loads",
                            f"clone {u.name} ({u.kind}) no longer loads: rc={rl.rc}",
                            {"out": rl.out[-4000:], "err": rl.err[-4000:]})


def check_acked_durable(w: World, mains_log: "Res | None" = None):
    """P5: every change a reply said it landed is still in the server's log."""
    if not w.acked:
        return
    r = mains_log or getattr(w, "probe_log", None)
    if r is None or r.rc != 0:
        return                                   # P1 reports this
    # the local `mochi log` prints "change N deps [...] by A I (k edits)";
    # `mochi log --remote` prints "    N  A  I".  Take an id from either.
    have = {int(m.group(1)) for m in re.finditer(r"(?m)^\s*(?:change\s+)?(\d+)\b", r.out)}
    gone = sorted(c for c in w.acked if c not in have)
    if gone:
        raise Violation("P5-acked-durable",
                        f"change(s) {gone} were acknowledged as landed and are no "
                        f"longer in the server's log ({w.acked[gone[0]]})",
                        {"log": r.out[-6000:], "acked": {str(k): v for k, v in w.acked.items()}})


# Paths the imported Cove store really has, so the rounds edit real files; the fallback
# fixture has p2only.txt, which is why it is first.
COVE_PATHS = ["p2only.txt", "README.md", "build-terminfo", "kitty/main.py",
              "docs/index.rst", "setup.py", "cove/cove.py"]


def p2_homes(w: World, tokens: set[str]) -> set[str]:
    """Where project two's bytes may legitimately be: its main, any of its
    workspaces, its conflict sides, its dropped-edit queue, or a landed change in
    its store. The same five places P3 allows for project one."""
    found: set[str] = set()
    blob = (w.server2 / ".mochi" / "objects").read_bytes()
    for t in tokens:
        if t.encode() in blob:
            found.add(t)
    for u in w.users:
        root = u.dir / "p2" / "ws"
        if root.is_dir():
            for f in root.rglob("*"):
                if f.is_file():
                    try:
                        b = f.read_bytes()
                    except OSError:
                        continue
                    for t in tokens:
                        if t.encode() in b:
                            found.add(t)
    return found


def check_project_isolation(w: World, touched_p2: bool, before2: dict[str, bytes]):
    """P7: nothing done to one project reaches the other project's store.

    The box serves several projects from one machine, one daemon and one store each
    (docs/mochid.md). Two things must hold, and both are checked by substring rather
    than by trusting the routing: the second project's store is byte-identical across
    any step that did not address it, and neither project's store ever contains the
    other's marker."""
    if not w.url2:
        return
    after2 = w.store_bytes(w.server2)
    if not touched_p2:
        for f in STORE_FILES + ["events.jsonl"]:
            if before2[f] != after2[f]:
                raise Violation(
                    "P7-project-isolation",
                    f"a step that addressed only project one changed project two's "
                    f".mochi/{f} ({len(before2[f])} B -> {len(after2[f])} B)",
                    {"file": f})
    one = (w.server / ".mochi" / "objects").read_bytes()
    two = (w.server2 / ".mochi" / "objects").read_bytes()
    if P2_MARK in one:
        raise Violation("P7-project-isolation",
                        "project two's marker is in project one's store objects")
    if w.p2_contaminated:
        return      # the rest is about content, which a filed bug has already moved
    r = w.sh.run("p2-log", [w.mochi, "log", "-n", LOG_ALL], w.server2)
    if r.rc != 0:
        raise Violation("P1-store-loads",
                        f"project two's store no longer loads: `mochi log` rc={r.rc}",
                        {"out": r.out[-3000:], "err": r.err[-3000:]})
    # project one's changes must not appear in project two's history
    if any("fuzz step" in ln or "fuzz churn" in ln or "fuzz concurrent" in ln
           for ln in r.out.splitlines()):
        raise Violation("P7-project-isolation",
                        "project one's changes appear in project two's log",
                        {"log": r.out[-3000:]})


def check_clone_prefix(w: World):
    """P4: a full clone's store files are byte-prefixes of the server's."""
    srv = w.server_sig()
    for u in w.users:
        if u.kind != "full" or not (u.dir / ".mochi" / "log").exists():
            continue
        mine = w.store_bytes(u.dir)
        for f in STORE_FILES:
            a, b = mine[f], srv[f]
            if len(a) > len(b) or b[:len(a)] != a:
                k = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]),
                         min(len(a), len(b)))
                raise Violation(
                    "P4-clone-prefix",
                    f"clone {u.name}/.mochi/{f} is not a prefix of the server's "
                    f"({len(a)} B vs {len(b)} B, first difference at byte {k})",
                    {"clone_len": len(a), "server_len": len(b), "at": k})


def check_no_lost_bytes(w: World):
    """P3: every submitted token is on main, in its workspace, or in a side."""
    if not w.at_risk:
        return
    hay = w.haystacks()
    missing = []
    for tok, ar in list(w.at_risk.items()):
        bt = tok.encode()
        where = [name for name, b in hay if bt in b]
        if where:
            w.at_risk.pop(tok, None)     # observed safe once: the submit kept it
            w.retired.add(tok)
        else:
            missing.append(ar)
    if missing:
        # Before calling anything lost, ask whether the bytes are still IN THE STORE.
        # A landing that drops another change's edits leaves them in a landed change,
        # retrievable with `mochi show --at N PATH` and flagged as an open dropped-edit
        # item -- not on main, not in a workspace, but not lost either. Only bytes that
        # are in no store at all were truly never kept. Keeping the two apart matters:
        # on head 1521 every remaining P3 hit was of the recoverable kind, and calling
        # those "lost user bytes" would have been a false alarm on a deployed fix.
        objs = (w.server / ".mochi" / "objects")
        blob = objs.read_bytes() if objs.is_file() else b""
        recoverable = [x for x in missing if x.token.encode() in blob]
        if len(recoverable) == len(missing):
            for x in missing:
                w.bump("bytes_recoverable_from_history")
                w.notes.append(
                    f"step {w.step}: {x.token} ({x.user} ws {x.ws} path {x.path}) is "
                    f"not on main and in no workspace, but IS in a landed change in "
                    f"the store (mochi show --at N {x.path}); {x.note}")
            return
        missing = [x for x in missing if x.token.encode() not in blob]
        m = missing[0]
        if all(w.recreated(x.path) for x in missing):
            known = ("[known family: C27-R-refresh-drops-edit-recreated, something in "
                     "this run replaced the file at that path] ")
        elif any(w.removed_only(x.path) for x in missing):
            known = ("[REGRESSION? a removed-only path, which C27-R-refresh-drops-edit "
                     "(1335) fixed] ")
        else:
            known = ""
        raise Violation(
            "P3-no-lost-bytes",
            f"{known}{len(missing)} submitted token(s) are in NO STORE AT ALL -- not "
            f"on main, in no workspace, in no conflict side and in no landed change; "
            f"first: {m.token} ({m.user} ws {m.ws} path {m.path}, submitted at step "
            f"{m.step}: {m.note})",
            {"missing": [vars(x) for x in missing[:20]],
             "searched": [n for n, _ in hay]})


def check_refusal_no_effect(w: World, before: dict[str, bytes], r: Res, what: str):
    """P2a: a refusal changed nothing in the store."""
    if r.rc in APPLIED or r.killed:
        return
    after = w.server_sig()
    for f in STORE_FILES + ["events.jsonl"]:
        if before[f] != after[f]:
            raise Violation(
                "P2-refusal-no-effect",
                f"{what} refused (exit {r.rc}) but .mochi/{f} changed "
                f"({len(before[f])} B -> {len(after[f])} B)",
                {"reply": r.text[-4000:], "file": f})


def check_land_reply(w: World, u: User, ws: str, r: Res, before_files: dict[str, bytes]):
    """P2b: a land's reply agrees with the store and the workspace."""
    j = r.jsonreply()
    if j is None:
        return
    if j.get("exit") != r.rc and not r.killed:
        raise Violation("P2-reply-exit",
                        f"land reply says exit {j.get('exit')} but the process exited {r.rc}",
                        {"reply": r.out[-4000:]})
    if r.rc not in APPLIED:
        return
    ch = j.get("change")
    if ch is not None:
        # the change it says it landed is in the log, with this agent
        rl = w.sh.run("log-after", [w.mochi, "log", "-n", LOG_ALL, "--remote", w.url],
                      u.dir)
        if rl.rc == 0 and f"{ch}" not in rl.out:
            raise Violation("P2-reply-effect",
                            f"land says it landed change {ch} but `mochi log` does not list it",
                            {"reply": r.out[-4000:], "log": rl.out[-6000:]})
    # what it flagged is open in `conflicts`
    flags = j.get("flags") or []
    if r.rc == EXIT_FLAGGED and flags and flags != ["clean"]:
        rc_ = w.sh.run("conf-after", [w.mochi, "conflicts", "--json", "--all",
                                      "--remote", w.url], u.dir)
        cj = rc_.jsonreply()
        if cj is not None:
            ids = {i.get("id") for i in cj.get("items", [])}
            want = f"L{ch}" if ch is not None else None
            if want and want not in ids:
                raise Violation("P2-reply-effect",
                                f"land exited flagged ({flags}) as change {ch} but "
                                f"`conflicts` has no item {want}",
                                {"reply": r.out[-4000:], "conflicts": rc_.out[-6000:]})
    # every conflict side the reply names must exist locally (bug 4's shape)
    sides = j.get("sides") or []
    if sides:
        d = ws_dir(w, u, ws)
        have = {str(p.relative_to(d)) for p in d.rglob("*") if p.is_file()} if d.is_dir() else set()
        cdir = [h for h in have if h.startswith(".mochi/conflicts/")]
        if not cdir:
            w.notes.append(
                f"step {w.step}: known bug 4: flagged land named {len(sides)} side(s) "
                f"but wrote no .mochi/conflicts/ in {u.name}/ws/{ws}")


def check_ws_new_reply(w: World, u: User, ws: str, r: Res):
    """P2c: `workspace new` says how many files it wrote; count them.

    With `--from`, the count in the reply is the base's and the carried paths are
    reported on their own line, so the two need adding up before comparing."""
    if r.rc != 0:
        return
    import re
    m = re.search(r"with (\d+) files", r.out)
    if not m:
        return
    said = int(m.group(1))
    mc = re.search(r"carried (\d+) changed or added and (\d+) removed", r.out)
    d = ws_dir(w, u, ws)
    got = len(ws_files(d))
    if mc:
        # the carried paths may be edits of base files or new ones; only a
        # count larger than base+carried or smaller than base-removed is wrong
        lo, hi = said - int(mc.group(2)), said + int(mc.group(1))
        if not (lo <= got <= hi):
            raise Violation("P2-reply-effect",
                            f"`workspace new {ws} --from` says {said} files and carried "
                            f"{mc.group(1)}/{mc.group(2)}, {got} are on disk",
                            {"reply": r.out[-2000:], "files": sorted(ws_files(d))[:50]})
        return
    if said != got:
        raise Violation("P2-reply-effect",
                        f"`workspace new {ws}` says {said} files, {got} are on disk",
                        {"reply": r.out[-2000:], "files": sorted(ws_files(d))[:50]})


# --------------------------------------------------------------------------
# the generator
# --------------------------------------------------------------------------

class Gen:
    def __init__(self, rng: random.Random, faults: bool, diskfull: bool = False,
                 obligations: bool = False, churn: bool = False,
                 projects: bool = False, diffsizes: bool = False,
                 cove: bool = False, modes: bool = False):
        self.rng = rng
        self.faults = faults
        self.diskfull = diskfull
        self.obligations = obligations
        self.churn = churn
        self.projects = projects
        self.diffsizes = diffsizes
        self.cove = cove
        self.modes = modes
        self.ctr = 0

    def tok(self, u: str, step: int) -> str:
        self.ctr += 1
        return f"TOK-{u}-s{step}-n{self.ctr}"

    def next_op(self, w: World) -> dict:
        rng = self.rng
        live = [u for u in w.users]
        u = rng.choice(live)
        wss = list(u.workspaces)
        weights: list[tuple[str, float]] = [
            ("clone", 6.0 if (u.kind != "bare" and not u.cloned) else 0.0),
            ("ws_new", 8.0 if len(wss) < 3 else 1.0),
            ("edit", 18.0 if wss else 0.0),
            ("land", 12.0 if wss else 0.0),
            ("resolve", 7.0),
            ("refresh", 6.0 if wss else 0.0),
            ("status", 3.0 if wss else 0.0),
            ("diff", 3.0 if wss else 0.0),
            ("log", 2.0),
            ("show", 2.0),
            ("conflicts", 3.0),
            ("pull", 5.0 if u.cloned else 0.0),
            ("fetch_history", 1.5 if (u.cloned and u.kind in ("ckpt", "head")) else 0.0),
            ("ws_rm", 1.0 if len(wss) > 1 else 0.0),
            ("reads", 5.0 if wss else 0.0),
            ("obligations", 3.0 if self.obligations else 0.5),
            ("claim", 4.0 if (wss and self.obligations) else 0.0),
            ("release", 2.5 if (wss and self.obligations) else 0.0),
            ("forge", 5.0),
            ("project2", (14.0 if self.projects else 0.0)),
            # Real-sized diffs. The lead's 21-file Cove landing hit the server's
            # memory cap (P2 owns that bug); this walks 1..50 files so the next
            # size-dependent failure shows up with its size attached.
            ("big_land", (18.0 if self.diffsizes else 2.0) if wss else 0.0),
            # The second project driven as a project, not as a side errand: rounds of
            # 2-4 concurrent landings from separate workspaces, each refreshed after.
            ("cove_round", 30.0 if self.cove else 0.0),
            # C27-R-modes (1591): the executable bit and symlinks, which Mochi did not
            # record before. A mode lives on the tree's create op with a placed
            # mode-change op, two changes that disagree are a modeConflict, and the
            # checkout writes WS/.mochi/modes for the trusted shell to apply.
            ("modes", (24.0 if self.modes else 3.0) if wss else 0.0),
            ("sorry_edit", 4.0 if (wss and self.obligations) else 0.0),
            # The family both refresh byte-loss findings came from: main removing a
            # path and putting a NEW file at it, under a workspace holding an unlanded
            # edit to the old one. Left in the ordinary mix so it keeps turning up,
            # and raised to the dominant weight by --churn.
            ("churn", (26.0 if self.churn else 4.0)
             if (wss and len(w.users) > 1) else 0.0),
        ]
        if self.faults:
            weights += [
                ("kill_land", 3.0 if wss else 0.0),
                ("kill_pull", 2.0 if u.cloned else 0.0),
                ("stale_lock", 2.5),
                ("concurrent", 3.0 if len(w.users) > 1 else 0.0),
                ("kill_daemon", 3.0 if wss else 0.0),
                ("lock_while_down", 2.0),
                ("fsize_land", 1.5 if wss else 0.0),
                ("fill_disk", 4.0 if (self.diskfull and wss) else 0.0),
                ("claim_race", 3.0 if (wss and self.obligations
                                        and len(w.users) > 1) else 0.0),
            ]
        pool = [(k, v) for k, v in weights if v > 0]
        kind = rng.choices([k for k, _ in pool], [v for _, v in pool])[0]
        op: dict = {"op": kind, "user": u.idx}
        if kind == "clone":
            op["mode"] = u.kind
        elif kind == "ws_new":
            # unique per user AND per run: two users sharing a workspace name means
            # sharing one server-side workspace id, which is its own bug
            # (C27-R-wsnew-adopts-id) and would muddy every finding it touches
            op["ws"] = f"w{u.idx + 1}s{w.step}{rng.choice('abcdef')}"
            op["base"] = rng.choice(["head", "head", "head", "change"])
            if wss and rng.random() < 0.2:
                op["from"] = rng.choice(wss)
        elif kind in ("edit",):
            op["ws"] = rng.choice(wss)
            op["edits"] = [self.one_edit(w, u, op["ws"]) for _ in range(rng.randint(1, 3))]
        elif kind in ("land", "kill_land", "fsize_land", "status", "diff", "refresh",
                      "reads", "ws_rm"):
            op["ws"] = rng.choice(wss) if wss else None
            if kind == "land":
                op["json"] = rng.random() < 0.6
            if kind == "kill_land":
                op["after"] = round(rng.uniform(0.02, 0.9), 3)
            if kind == "fsize_land":
                op["fsize"] = rng.choice([1, 2, 8, 40])
            if kind == "reads":
                op["paths"] = list({pick_path(rng, EDIT_TEXT_PATHS, HOT_TEXT_PATHS)
                                    for _ in range(rng.randint(1, 3))})
        elif kind == "resolve":
            op["pick"] = rng.choice(["ours", "theirs", "merge", "empty"])
            op["n"] = rng.randint(1, 3)
            op["where"] = rng.choice(["new", "new", "existing"])
            if op["where"] == "existing" and wss:
                op["ws"] = rng.choice(wss)
        elif kind == "show":
            op["path"] = rng.choice(PATHS)
        elif kind in ("kill_pull", "kill_daemon"):
            op["after"] = round(rng.uniform(0.0, 0.5), 3)
        elif kind == "fill_disk":
            op["mb"] = rng.choice([1, 2, 4])
        elif kind == "stale_lock":
            op["where"] = rng.choice(["clone", "server"]) if u.cloned else "server"
        elif kind in ("concurrent", "claim_race"):
            op["other"] = rng.choice([x.idx for x in w.users if x.idx != u.idx])
            if kind == "claim_race":
                op["ws"] = rng.choice(wss) if wss else None
        elif kind in ("claim", "release"):
            op["ws"] = rng.choice(wss) if wss else None
            op["which"] = rng.randint(0, 4)
            op["bogus"] = rng.random() < 0.15
        elif kind == "churn":
            op["ws"] = rng.choice(wss)
            op["other"] = rng.choice([x.idx for x in w.users if x.idx != u.idx])
            op["other_ws"] = rng.randint(0, 3)
            op["path"] = pick_path(rng, EDIT_TEXT_PATHS, HOT_TEXT_PATHS)
            op["alt"] = rng.choice([q for q in EDIT_TEXT_PATHS if q != op["path"]])
            op["kind"] = rng.choice(["remove_recreate", "remove_recreate_same",
                                     "rename_back", "rename_cycle",
                                     "to_dir_and_back", "case_cycle"])
            op["token"] = self.tok(u.name, w.step)
        elif kind == "big_land":
            op["ws"] = rng.choice(wss)
            op["n"] = rng.choice([1, 2, 3, 5, 8, 13, 21, 34, 50])
            op["lines"] = rng.choice([1, 20, 200])
            op["token"] = self.tok(u.name, w.step)
        elif kind == "modes":
            op["ws"] = rng.choice(wss)
            op["path"] = pick_path(rng, EDIT_TEXT_PATHS, HOT_TEXT_PATHS)
            op["what"] = rng.choice(["chmod_exe", "chmod_plain", "make_link",
                                     "link_to_file", "rename_exe", "delete_exe",
                                     "race_exe_vs_plain", "race_exe_vs_link"])
            op["other"] = rng.choice([x.idx for x in w.users if x.idx != u.idx]) \
                if len(w.users) > 1 else u.idx
            op["other_ws"] = rng.randint(0, 3)
            op["token"] = self.tok(u.name, w.step)
        elif kind == "cove_round":
            op["n"] = rng.randint(2, 4)
            op["paths"] = [rng.choice(COVE_PATHS) for _ in range(op["n"])]
            op["same"] = rng.random() < 0.5      # half the rounds collide on one path
            op["token"] = self.tok(u.name, w.step)
        elif kind == "project2":
            op["what"] = rng.choice(["ws_new", "land", "log", "conflicts", "show",
                                     "clone", "cross_remote"])
            op["ws"] = f"p2{u.idx + 1}s{w.step}"
            op["token"] = self.tok("p2" + u.name, w.step)
        elif kind == "forge":
            op["queries"] = rng.sample(FORGE_QUERIES, rng.randint(2, 5))
        elif kind == "sorry_edit":
            op["ws"] = rng.choice(wss) if wss else None
            op["how"] = rng.choice(["prove", "add", "rename"])
            op["n"] = rng.randint(1, 3)
        return op

    def one_edit(self, w: World, u: User, ws: str) -> dict:
        rng = self.rng
        kind = rng.choices(
            ["append", "set_line", "same_line", "delete", "rename", "empty",
             "binary", "mkfile"],
            [22, 18, 14, 8, 7, 7, 7, 17])[0]
        e: dict = {"kind": kind}
        if kind == "same_line":
            e["path"] = "f.txt"
            e["line"] = rng.choice([0, 1])
        elif kind == "rename":
            e["path"] = pick_path(rng, EDIT_TEXT_PATHS, HOT_TEXT_PATHS)
            e["to"] = pick_path(rng, [p for p in EDIT_TEXT_PATHS if p != e["path"]],
                                HOT_TEXT_PATHS)
        else:
            pool = EDIT_PATHS if kind in ("delete", "binary") else EDIT_TEXT_PATHS
            e["path"] = pick_path(rng, pool, HOT_PATHS if kind in ("delete", "binary")
                                  else HOT_TEXT_PATHS)
        if kind in ("append", "set_line", "same_line", "mkfile", "binary"):
            e["token"] = self.tok(u.name, w.step)
        if kind == "set_line":
            e["line"] = rng.randint(0, 4)
        if kind == "binary":
            e["seed"] = rng.randint(0, 10 ** 9)
        return e


# --------------------------------------------------------------------------
# executing one op
# --------------------------------------------------------------------------

# The edit kinds that can leave a NEW KEY at a path, which is the whole of the
# C27-R-refresh-drops-edit-recreated family: the file at the path stops being the one
# the base holds. Recorded per run so a later loss there is tagged as that family
# rather than read as a new mechanism.
RECREATING = ("delete", "mkfile", "rename", "binary", "empty")


def apply_edit(w: World, u: User, ws: str, e: dict) -> set[str]:
    """Make one edit; return the tokens it deliberately removed."""
    if e["kind"] in RECREATING:
        w.churned.add(e["path"])
        if e.get("to"):
            w.churned.add(e["to"])
    was = {q: (d / q).is_file() for q in (e["path"], e.get("to")) if q
           for d in [ws_dir(w, u, ws)]}
    d = ws_dir(w, u, ws)
    if not d.is_dir():
        return set()
    p = d / e["path"]
    kind = e["kind"]
    removed: set[str] = set()
    before = p.read_bytes() if p.is_file() else None

    def lines(b: bytes) -> list[bytes]:
        return b.split(b"\n")

    if kind == "append":
        p.parent.mkdir(parents=True, exist_ok=True)
        with open(p, "ab") as f:
            f.write(e["token"].encode() + b"\n")
    elif kind == "mkfile":
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(e["token"].encode() + b"\n")
        if before is not None:
            removed |= tokens_in(before)
    elif kind in ("set_line", "same_line"):
        p.parent.mkdir(parents=True, exist_ok=True)
        ls = lines(before) if before is not None else [b""]
        i = min(e["line"], max(0, len(ls) - 1))
        removed |= tokens_in(ls[i])
        ls[i] = e["token"].encode()
        p.write_bytes(b"\n".join(ls))
    elif kind == "delete":
        if before is not None:
            removed |= tokens_in(before)
            p.unlink()
    elif kind == "rename":
        if before is not None:
            to = d / e["to"]
            to.parent.mkdir(parents=True, exist_ok=True)
            if to.is_file():
                removed |= tokens_in(to.read_bytes())
            p.unlink()
            to.write_bytes(before)
    elif kind == "empty":
        if before is not None:
            removed |= tokens_in(before)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(b"")
    elif kind == "binary":
        if before is not None:
            removed |= tokens_in(before)
        rng = random.Random(e["seed"])
        blob = bytes(rng.randrange(256) for _ in range(200))
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(blob[:100] + e["token"].encode() + blob[100:] + b"\x00\xff")
    for q, b4 in was.items():
        w.mark_path(q, b4, (d / q).is_file())
    return removed


ACKRE = re.compile(r"change (\d+) landed")


def ack_change(r: Res) -> int | None:
    """The change id a reply says it landed, from text or JSON."""
    j = r.jsonreply()
    if j and isinstance(j.get("change"), int) and (j.get("flags") or []) and j.get("exit") in APPLIED:
        return j["change"]
    m = ACKRE.search(r.out)
    return int(m.group(1)) if m else None


FORGE_QUERIES = ["changes", "files", "conflicts", "tree", "histories", "raws",
                 "bundle", "change/1", "search/fuzz"]


def http_get(url: str) -> tuple[int, bytes]:
    import urllib.request
    import urllib.error
    try:
        with urllib.request.urlopen(url, timeout=30) as r:
            return r.status, r.read()
    except urllib.error.HTTPError as e:
        return e.code, e.read()
    except Exception as e:
        return -1, str(e).encode()


def check_forge_http(w: World, queries: list[str]) -> list[Res]:
    """P6: every forge query answers the same over HTTP as it does from the store,
    and a query it cannot answer is an error status, never a 200 with null."""
    out: list[Res] = []
    w.snap_probe()                 # compare against the store as it is right now
    for q in queries:
        local = w.sh.run(f"forge-{q}", [w.mochi, "forge"] + q.split("/"), w.probe)
        code, body = http_get(f"{w.url}/api/forge/{q}")
        out.append(Res(f"http-forge-{q}", ["GET", q], str(w.probe), code,
                       dec(body[:4000]), "", 0.0))
        if local.rc == 0:
            if code != 200:
                raise Violation(
                    "P6-forge-http",
                    f"`mochi forge {q}` answers from the store but GET "
                    f"/api/forge/{q} returned {code}",
                    {"local": local.out[-3000:], "http": dec(body[:3000])})
            if dec(body).strip() != local.out.strip():
                raise Violation(
                    "P6-forge-http",
                    f"GET /api/forge/{q} differs from `mochi forge {q}` on the "
                    f"same store ({len(body)} B vs {len(enc(local.out))} B)",
                    {"local": local.out[-3000:], "http": dec(body[:3000])})
        else:
            if code == 200:
                raise Violation(
                    "P6-forge-http",
                    f"`mochi forge {q}` fails on the store (rc={local.rc}) but GET "
                    f"/api/forge/{q} answered 200",
                    {"local": local.text[-3000:], "http": dec(body[:3000])})
    # a query that does not exist must not be a 200
    code, body = http_get(f"{w.url}/api/forge/no-such-query-xyz")
    if code == 200:
        raise Violation("P6-forge-http",
                        "GET /api/forge/no-such-query-xyz answered 200",
                        {"http": dec(body[:2000])})
    # and raw bytes must be the file's bytes
    mains, _ = w.main_files()
    for path, want in list(mains.items())[:3]:
        from urllib.parse import quote
        code, body = http_get(f"{w.url}/api/forge/raw/{quote(path)}")
        if code != 200:
            continue
        try:
            got = bytes(json.loads(body)["raw"])
        except Exception:
            continue
        if got != want:
            raise Violation("P6-forge-http",
                            f"GET /api/forge/raw/{path} is not the file's bytes "
                            f"({len(got)} B vs {len(want)} B)",
                            {"path": path})
    return out


def obligation_rows(w: World, u: User) -> list[dict]:
    r = w.sh.run("obl-rows", [w.mochi, "obligations", "--json", "--remote", w.url],
                 u.dir)
    j = r.jsonreply()
    return (j or {}).get("obligations", []) or []


def check_claim_reply(w: World, u: User, ob: str, r: Res, before: list[dict], kind: str):
    """P2h: a claim or release that exits 0 is the holder `obligations` reports;
    one that refuses left the holder exactly as it was."""
    j = r.jsonreply()
    after = {x["id"]: x.get("holder") for x in obligation_rows(w, u)}
    was = {x["id"]: x.get("holder") for x in before}
    if r.rc == EXIT_OK:
        want = j.get("holder") if j else None
        if ob in after and after[ob] != want:
            raise Violation("P2-reply-effect",
                            f"{kind} {ob} exited 0 saying holder={want!r} but "
                            f"`obligations` reports {after[ob]!r}",
                            {"reply": r.out[-3000:]})
    elif not r.killed:
        if ob in was and ob in after and was[ob] != after[ob]:
            raise Violation("P2-refusal-no-effect",
                            f"{kind} {ob} refused (exit {r.rc}) but the holder went "
                            f"from {was[ob]!r} to {after[ob]!r}",
                            {"reply": r.text[-3000:]})


def disk_modes(d: Path) -> dict[str, str]:
    """What the files in a workspace actually are on disk: exe, link or plain."""
    out: dict[str, str] = {}
    if not d.is_dir():
        return out
    for f in d.rglob("*"):
        if ".mochi" in f.relative_to(d).parts:
            continue
        q = str(f.relative_to(d))
        if f.is_symlink():
            out[q] = "link"
        elif f.is_file():
            out[q] = "exe" if os.access(f, os.X_OK) else "plain"
    return out


def declared_modes(d: Path) -> dict[str, str]:
    """What WS/.mochi/modes says: `exe PATH` / `link PATH`, everything else plain."""
    f = d / ".mochi" / "modes"
    out: dict[str, str] = {}
    if f.is_file():
        for line in f.read_text(errors="replace").splitlines():
            parts = line.split(" ", 1)
            if len(parts) == 2 and parts[0] in ("exe", "link"):
                out[parts[1]] = parts[0]
    return out


def check_modes_applied(w: World, u: User, ws: str, r: Res):
    """P8 (C27-R-modes): the checkout's bits and symlinks are the merged mode state.

    `WS/.mochi/modes` is what the core decided; the shell applies it (Main.applyModes).
    So every path the file names must BE that on disk, and no path may be executable or
    a symlink that the file does not name -- otherwise a bit survived from an earlier
    checkout or was invented by the shell."""
    if r.rc not in APPLIED:
        return
    d = ws_dir(w, u, ws)
    if not d.is_dir():
        return
    want, have = declared_modes(d), disk_modes(d)
    for q, m in want.items():
        got = have.get(q)
        if got is None:
            continue                      # the path is not checked out (conflicted)
        if got != m:
            raise Violation(
                "P8-modes-applied",
                f".mochi/modes says {m} {q} but on disk it is {got}",
                {"declared": want, "disk": {k: v for k, v in have.items()
                                            if v != "plain"}, "reply": r.text[-2000:]})
    for q, got in have.items():
        if got != "plain" and q not in want:
            raise Violation(
                "P8-modes-applied",
                f"{q} is {got} on disk and .mochi/modes does not say so",
                {"declared": want, "disk": {k: v for k, v in have.items()
                                            if v != "plain"}, "reply": r.text[-2000:]})
    for m in have.values():
        w.bump("mode_on_disk_" + m)


def note_land(w: World, r: Res):
    """Count what landings actually did. A sweep where nothing lands tests nothing of
    the workflow, and has said so three times only in hindsight: once when the Lean
    text gate refused every land (finding 6), once when the bigger-store seeding
    replaced the fixture, and once when --obligations reported 120 clean seeds in
    which all 132 landing attempts were refused. `land_ok` is the number to read
    before believing a green sweep."""
    if r.rc in APPLIED:
        w.bump("land_ok")
    elif "text gate" in r.text:
        w.bump("land_refused_text_gate")
    else:
        w.bump(f"land_refused_{r.rc}")


def open_ids(w: World, u: User, kinds=("file", "landing", "dropped")) -> list[dict]:
    r = w.sh.run("conf-ids", [w.mochi, "conflicts", "--json", "--remote", w.url], u.dir)
    j = r.jsonreply()
    if not j:
        return []
    return [i for i in j.get("items", []) if i.get("open") and i.get("kind") in kinds]


def do_op(w: World, op: dict) -> list[Res]:
    u = w.users[op["user"]]
    M, URL = w.mochi, w.url
    kind = op["op"]
    out: list[Res] = []
    before = w.server_sig()

    if kind == "clone":
        mode = {"full": "--full", "head": "--head", "ckpt": "--checkpoint"}.get(op["mode"])
        argv = [M, "clone"] + ([mode] if mode else []) + [URL, "."]
        r = w.sh.run(f"clone-{u.name}", argv, u.dir)
        out.append(r)
        if r.rc == 0:
            u.cloned = True
        check_refusal_no_effect(w, before, r, "clone")

    elif kind == "ws_new":
        base = "head"
        if op.get("base") == "change":
            rl = w.sh.run("log-base", [M, "log", "-n", LOG_ALL, "--remote", URL], u.dir)
            nums = [ln.split()[0] for ln in rl.out.splitlines() if ln.strip()[:1].isdigit()]
            base = nums[0] if nums else "head"
        argv = [M, "workspace", "new", op["ws"], "--base", base]
        if op.get("from") in u.workspaces:
            argv += ["--from", op["from"]]
        argv += ["--remote", URL]
        r = w.sh.run(f"wsnew-{op['ws']}", argv, u.dir)
        out.append(r)
        if r.rc == 0:
            u.workspaces[op["ws"]] = Ws(op["ws"], u.idx)
            check_ws_new_reply(w, u, op["ws"], r)
        check_refusal_no_effect(w, before, r, "workspace new")

    elif kind == "edit":
        ws = u.workspaces.get(op["ws"])
        if ws:
            for e in op["edits"]:
                ws.pending_removals |= apply_edit(w, u, ws.name, e)

    elif kind == "reads":
        ws = u.workspaces.get(op["ws"])
        if ws:
            d = ws_dir(w, u, ws.name)
            if d.is_dir():
                (d / ".mochi").mkdir(exist_ok=True)
                (d / ".mochi" / "reads").write_text("".join(p + "\n" for p in op["paths"]))

    elif kind in ("land", "kill_land", "fsize_land"):
        ws = u.workspaces.get(op.get("ws"))
        if ws:
            d = ws_dir(w, u, ws.name)
            pt = path_tokens(d)
            argv = [M, "land", "--agent", u.name,
                    "--intent", f"fuzz step {w.step} by {u.name}"]
            if op.get("json"):
                argv.append("--json")
            argv += [ws.name, "--remote", URL]
            if kind == "kill_land":
                r = w.sh.run_and_kill(f"land-kill-{ws.name}", argv, u.dir, op["after"])
            elif kind == "fsize_land":
                r = w.sh.run(f"land-fsize-{ws.name}", argv, u.dir, fsize=op["fsize"])
            else:
                r = w.sh.run(f"land-{ws.name}", argv, u.dir)
            out.append(r)
            if r.rc in APPLIED or r.killed:
                w.submit(ws, pt, f"{kind} exit {r.rc}{' (killed)' if r.killed else ''}")
            ack = ack_change(r)
            if ack is not None and r.rc in APPLIED:
                w.acked[ack] = f"step {w.step}: {kind} {u.name}/{ws.name} exit {r.rc}"
            if r.rc in APPLIED:
                w.retire(ws.pending_removals, f"{u.name} landed a removal from {ws.name}")
                ws.pending_removals = set()
                ws.submitted = True
            note_land(w, r)
            if r.rc == EXIT_FLAGGED:
                w.bump("flagged_landings")
            j = r.jsonreply()
            for f in ((j or {}).get("flags") or []):
                if f != "clean":
                    w.bump(f"flag_{f}")
            if kind == "land":
                check_refusal_no_effect(w, before, r, "land")
                check_land_reply(w, u, ws.name, r, pt)

    elif kind == "resolve":
        items = open_ids(w, u)
        if items:
            ids = [i["id"] for i in items[:op["n"]]]
            reuse = op.get("where") == "existing" and op.get("ws") in u.workspaces
            if reuse:
                rws = op["ws"]
                # a real agent refreshes before resolving in a workspace it kept
                rn = w.sh.run("resolve-refresh", [M, "refresh", rws, "--remote", URL],
                              u.dir)
                out.append(rn)
                rn = Res("resolve-reuse", [], str(u.dir), 0, "", "", 0.0)
            else:
                rws = f"r{u.idx + 1}s{w.step}"
                rn = w.sh.run("resolve-wsnew", [M, "workspace", "new", rws, "--base",
                                                "head", "--remote", URL], u.dir)
                out.append(rn)
            if rn.rc == 0:
                u.workspaces.setdefault(rws, Ws(rws, u.idx))
                d = ws_dir(w, u, rws)
                paths = [i.get("path") for i in items if i.get("path")]
                tok = f"TOK-{u.name}-s{w.step}-res"
                for p in paths:
                    f = d / p
                    f.parent.mkdir(parents=True, exist_ok=True)
                    if op["pick"] == "empty":
                        f.write_bytes(b"")
                    elif op["pick"] == "merge":
                        old = f.read_bytes() if f.is_file() else b""
                        f.write_bytes(old + tok.encode() + b"\n")
                    elif op["pick"] == "ours":
                        pass
                    else:
                        f.write_bytes(tok.encode() + b"\n")
                if paths:
                    (d / ".mochi").mkdir(exist_ok=True)
                    (d / ".mochi" / "reads").write_text("".join(p + "\n" for p in paths))
                pt = path_tokens(d)
                before2 = w.server_sig()
                argv = [M, "resolve"] + ids + ["--workspace", rws, "--json", "--remote", URL]
                r = w.sh.run(f"resolve-{'-'.join(ids)}", argv, u.dir)
                out.append(r)
                if r.rc in APPLIED:
                    w.submit(u.workspaces[rws], pt, f"resolve {ids} exit {r.rc}")
                else:
                    # a refused resolve decided nothing; its own bytes stay in its ws
                    pass
                check_refusal_no_effect(w, before2, r, f"resolve {ids}")
                w.bump("resolve_ok" if r.rc == EXIT_OK else f"resolve_exit_{r.rc}")
                if r.rc in APPLIED:
                    check_resolve_closed(w, u, ids, r)

    elif kind == "refresh":
        ws = u.workspaces.get(op["ws"])
        if ws:
            d = ws_dir(w, u, ws.name)
            pt = path_tokens(d)
            r = w.sh.run(f"refresh-{ws.name}", [M, "refresh", ws.name, "--remote", URL], u.dir)
            out.append(r)
            # a refresh moves the workspace; whatever it held must survive in the
            # workspace (sides included), or on main
            if r.rc in APPLIED:
                w.submit(ws, pt, f"refresh {ws.name} exit {r.rc}")
            ack = ack_change(r)
            if ack is not None and r.rc in APPLIED:
                w.acked[ack] = f"step {w.step}: refresh {u.name}/{ws.name} landed it"
            w.bump("refresh_ok" if r.rc == EXIT_OK else f"refresh_exit_{r.rc}")
            if "also changed:" in r.text:
                w.bump("refresh_also_changed")   # the finding-0 shape
            check_refusal_no_effect(w, before, r, "refresh")

    elif kind == "status":
        ws = u.workspaces.get(op["ws"])
        if ws:
            r = w.sh.run("status", [M, "workspace", "status", ws.name, "--json",
                                    "--remote", URL], u.dir)
            out.append(r)
            check_status_reply(w, u, ws.name, r)

    elif kind == "diff":
        ws = u.workspaces.get(op["ws"])
        if ws:
            rd = w.sh.run("diff", [M, "diff", ws.name, "--remote", URL], u.dir)
            out.append(rd)
            rs = w.sh.run("diff-status", [M, "workspace", "status", ws.name, "--json",
                                          "--remote", URL], u.dir)
            out.append(rs)
            check_diff_vs_status(w, u, ws.name, rd, rs)

    elif kind == "log":
        out.append(w.sh.run("log", [M, "log", "--remote", URL], u.dir))

    elif kind == "show":
        out.append(w.sh.run("show", [M, "show", op["path"], "--remote", URL], u.dir))

    elif kind == "conflicts":
        out.append(w.sh.run("conflicts", [M, "conflicts", "--remote", URL], u.dir))

    elif kind == "pull":
        pre = w.store_bytes(u.dir)
        r = w.sh.run(f"pull-{u.name}", [M, "pull"], u.dir)
        out.append(r)
        post = w.store_bytes(u.dir)
        if r.rc != 0 and "already up to date" not in r.text:
            for f in STORE_FILES:
                if pre[f] != post[f]:
                    raise Violation("P2-refusal-no-effect",
                                    f"pull refused (exit {r.rc}) but changed "
                                    f"{u.name}/.mochi/{f}", {"reply": r.text[-4000:]})

    elif kind == "obligations":
        out.append(w.sh.run("obligations", [M, "obligations", "--json",
                                            "--remote", URL], u.dir))

    elif kind in ("claim", "release"):
        ws = u.workspaces.get(op.get("ws"))
        if ws:
            rows = obligation_rows(w, u)
            if op.get("bogus") or not rows:
                ob = f"no-such@{w.step:04x}"
            else:
                ob = rows[op["which"] % len(rows)]["id"]
            r = w.sh.run(f"{kind}-{ob[:24]}",
                         [M, kind, ob, "--workspace", ws.name, "--json",
                          "--remote", URL], u.dir)
            out.append(r)
            ack = ack_change(r)
            if ack is not None and r.rc in APPLIED:
                w.acked[ack] = f"step {w.step}: {kind} {ob} by {u.name}"
            check_claim_reply(w, u, ob, r, rows, kind)

    elif kind == "claim_race":
        # two users claim the same obligation at the same instant: exactly one
        # may win, and the loser must not be recorded as the holder
        other = w.users[op["other"]]
        rows = obligation_rows(w, u)
        a = u.workspaces.get(op.get("ws"))
        b = next(iter(other.workspaces), None)
        if rows and a and b:
            ob = rows[w.step % len(rows)]["id"]
            procs = []
            for who, wsn in ((u, a.name), (other, b)):
                argv = [M, "claim", ob, "--workspace", wsn, "--json", "--remote", URL]
                procs.append(((who, wsn), subprocess.Popen(
                    _scoped(argv, None, None), cwd=str(who.dir),
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=w.sh.env)))
            winners = []
            for (who, wsn), pr in procs:
                o_, e_ = pr.communicate(timeout=180)
                r = Res(f"claim-race-{who.name}", [], str(who.dir), pr.returncode,
                        dec(o_ or b""), dec(e_ or b""), 0.0)
                w.sh.tail.append(r)
                out.append(r)
                if r.rc == EXIT_OK:
                    winners.append(wsn)         # the holder is the workspace id
                ack = ack_change(r)
                if ack is not None and r.rc in APPLIED:
                    w.acked[ack] = f"step {w.step}: claim race won by {who.name}"
            holder = {x["id"]: x.get("holder") for x in obligation_rows(w, u)}.get(ob)
            # the holder an obligation records is the workspace id, and workspace
            # names are only unique per user, so two claims from same-named
            # workspaces are the same claim and may both succeed
            if len(set(winners)) > 1:
                raise Violation("P2-reply-effect",
                                f"two simultaneous claims of {ob} from different "
                                f"workspaces both exited 0 ({winners}); the holder "
                                f"is {holder!r}",
                                {"replies": [r.out[-1500:] for r in out[-2:]]})
            if winners and holder not in winners:
                raise Violation("P2-reply-effect",
                                f"claim of {ob} exited 0 for workspace {winners[0]} "
                                f"but the holder is {holder!r}",
                                {"replies": [r.out[-1500:] for r in out[-2:]]})
            w.notes.append(f"step {w.step}: claim race on {ob}: winner "
                           f"{winners or 'none'}, holder {holder!r}")

    elif kind == "churn":
        # One agent holds an UNLANDED edit at a path while another removes it from main
        # and puts a new file there -- by deleting and re-creating it, or by renaming it
        # away and back. Both refresh byte-loss findings live here: the new file is a
        # new key, so nothing relates the holder's edit to it
        # (C27-R-refresh-drops-edit, C27-R-refresh-drops-edit-recreated).
        holder = u.workspaces.get(op["ws"])
        other = w.users[op["other"]]
        ows = sorted(other.workspaces)
        if holder and ows:
            ows = ows[op["other_ws"] % len(ows)]
            hd, od = ws_dir(w, u, holder.name), ws_dir(w, other, ows)
            path, alt, tok = op["path"], op["alt"], op["token"]
            if hd.is_dir() and od.is_dir():
                # the holder's unlanded edit, which must survive whatever main does
                hf = hd / path
                hf.parent.mkdir(parents=True, exist_ok=True)
                hf.write_bytes(tok.encode() + b"\n")
                kept = (od / path).read_bytes() if (od / path).is_file() else b"churned\n"

                def land_other(label):
                    argv = [M, "land", "--agent", other.name, "--intent",
                            f"fuzz churn {op['kind']} step {w.step}", ows, "--remote", URL]
                    r = w.sh.run(f"churn-{label}", argv, other.dir)
                    out.append(r)
                    note_land(w, r)
                    ack = ack_change(r)
                    if ack is not None and r.rc in APPLIED:
                        w.acked[ack] = f"step {w.step}: churn {label} by {other.name}"
                    return r

                of = od / path
                if op["kind"] in ("remove_recreate", "remove_recreate_same"):
                    if of.is_file():
                        of.unlink()
                    land_other("remove")
                    of.parent.mkdir(parents=True, exist_ok=True)
                    of.write_bytes(kept if op["kind"] == "remove_recreate_same"
                                   else b"recreated by " + other.name.encode() + b"\n")
                    land_other("recreate")
                elif op["kind"] == "to_dir_and_back":
                    # the path stops being a file and becomes a directory, then is a
                    # file again: the tree shape changes under the holder's edit
                    if of.is_file():
                        of.unlink()
                    inner = od / path / "inner.txt"
                    inner.parent.mkdir(parents=True, exist_ok=True)
                    inner.write_bytes(b"inner by " + other.name.encode() + b"\n")
                    land_other("to-dir")
                    if inner.is_file():
                        inner.unlink()
                    try:
                        (od / path).rmdir()
                    except OSError:
                        pass
                    of.parent.mkdir(parents=True, exist_ok=True)
                    of.write_bytes(kept)
                    land_other("back-to-file")
                elif op["kind"] == "case_cycle":
                    # only the case of the last component changes, and changes back
                    parts = path.rsplit("/", 1)
                    upper = (parts[0] + "/" if len(parts) == 2 else "") + parts[-1].upper()
                    uf = od / upper
                    if of.is_file() and upper != path:
                        uf.parent.mkdir(parents=True, exist_ok=True)
                        of.rename(uf)
                    land_other("case-away")
                    if uf.is_file() and upper != path:
                        uf.rename(of)
                    land_other("case-back")
                else:
                    hop = alt if op["kind"] == "rename_back" else op["path"] + ".tmp"
                    tf = od / hop
                    if of.is_file():
                        tf.parent.mkdir(parents=True, exist_ok=True)
                        if tf.is_file():
                            tf.unlink()
                        of.rename(tf)
                    land_other("rename-away")
                    if tf.is_file():
                        of.parent.mkdir(parents=True, exist_ok=True)
                        tf.rename(of)
                    land_other("rename-back")
                w.churned.add(path)
                w.mark_path(path, True, False)   # every churn route removes it first
                w.mark_path(path, False, True)   # and then puts a new file there
                w.notes.append(f"step {w.step}: churn {op['kind']} on {path} by "
                               f"{other.name}/{ows}, held by {u.name}/{holder.name}")
                # now the holder does what the notes and the replies tell it to do
                pt = path_tokens(hd)
                before2 = w.server_sig()
                r = w.sh.run(f"churn-refresh-{holder.name}",
                             [M, "refresh", holder.name, "--remote", URL], u.dir)
                out.append(r)
                if r.rc in APPLIED:
                    w.submit(holder, pt, f"refresh after a {op['kind']} churn on {path}")
                ack = ack_change(r)
                if ack is not None and r.rc in APPLIED:
                    w.acked[ack] = f"step {w.step}: churn refresh by {u.name}"
                w.bump("churn_" + op["kind"])
                w.bump("churn_refresh_ok" if r.rc == EXIT_OK
                       else f"churn_refresh_exit_{r.rc}")
                if "also changed:" in r.text:
                    w.bump("churn_also_changed")
                check_refusal_no_effect(w, before2, r, f"refresh after a churn")

    elif kind == "big_land":
        ws = u.workspaces.get(op["ws"])
        if ws:
            d = ws_dir(w, u, ws.name)
            if d.is_dir():
                n, lines, tok = op["n"], op["lines"], op["token"]
                for i in range(n):
                    f = d / "gen" / f"g{i:03d}.txt"
                    f.parent.mkdir(parents=True, exist_ok=True)
                    f.write_bytes(b"".join(
                        f"{tok} file {i} line {k}\n".encode() for k in range(lines)))
                pt = path_tokens(d)
                before2 = w.server_sig()
                r = w.sh.run(f"bigland-{n}", [M, "land", "--agent", u.name, "--intent",
                                              f"fuzz {n}-file diff step {w.step}",
                                              ws.name, "--remote", URL], u.dir,
                             timeout=600)
                out.append(r)
                note_land(w, r)
                w.bump(f"big_land_{n}_files_"
                       + ("ok" if r.rc in APPLIED else f"exit_{r.rc}"))
                if r.rc in APPLIED:
                    w.submit(ws, pt, f"{n}-file landing, {lines} lines each")
                    ack = ack_change(r)
                    if ack is not None:
                        w.acked[ack] = f"step {w.step}: {n}-file landing by {u.name}"
                else:
                    # a refused landing of any size must have changed nothing
                    check_refusal_no_effect(w, before2, r, f"a {n}-file landing")
                    w.notes.append(f"step {w.step}: a {n}-file landing ({lines} lines "
                                   f"each) was refused, exit {r.rc}: "
                                   f"{r.text.strip()[:160]}")

    elif kind == "modes":
        ws = u.workspaces.get(op["ws"])
        if ws:
            d = ws_dir(w, u, ws.name)
            path, what, tok = op["path"], op["what"], op["token"]
            f = d / path
            if d.is_dir():
                before_bytes = f.read_bytes() if f.is_file() and not f.is_symlink() else b""
                f.parent.mkdir(parents=True, exist_ok=True)
                if what == "chmod_exe":
                    if not f.exists():
                        f.write_bytes(tok.encode() + b"\n")
                    elif f.is_file() and not f.is_symlink():
                        with open(f, "ab") as fh:
                            fh.write(tok.encode() + b"\n")
                    os.chmod(f, 0o755)
                elif what == "chmod_plain":
                    if f.is_file() and not f.is_symlink():
                        os.chmod(f, 0o644)
                elif what == "make_link":
                    # the path becomes a symlink to another fixture path
                    tgt = op.get("alt") or "README.md"
                    if f.exists() or f.is_symlink():
                        f.unlink()
                    f.symlink_to(tgt)
                elif what == "link_to_file":
                    # a symlink becomes a plain file again
                    if f.is_symlink():
                        f.unlink()
                    f.write_bytes(tok.encode() + b"\n")
                elif what == "rename_exe":
                    to = d / (path + ".moved")
                    if f.is_file() or f.is_symlink():
                        if not f.is_symlink():
                            os.chmod(f, 0o755)
                        f.rename(to)
                elif what == "delete_exe":
                    if f.is_file() or f.is_symlink():
                        f.unlink()
                elif what.startswith("race_"):
                    # two users set DIFFERENT modes on the same path, then both land:
                    # the modes disagree, which is what modeConflict is the question for
                    other = w.users[op["other"]]
                    ows = sorted(other.workspaces)
                    if ows:
                        own = ows[op["other_ws"] % len(ows)]
                        od = ws_dir(w, other, own)
                        of = od / path
                        if f.is_file() and not f.is_symlink():
                            os.chmod(f, 0o755)
                        elif not f.exists():
                            f.write_bytes(tok.encode() + b"\n")
                            os.chmod(f, 0o755)
                        if od.is_dir():
                            if what == "race_exe_vs_link":
                                if of.exists() or of.is_symlink():
                                    of.unlink()
                                of.symlink_to("README.md")
                            else:
                                if not of.exists():
                                    of.write_bytes(tok.encode() + b"\n")
                                if of.is_file() and not of.is_symlink():
                                    os.chmod(of, 0o644)
                            rr = w.sh.run(f"modes-land-other-{own}",
                                          [M, "land", "--agent", other.name, "--intent",
                                           f"fuzz modes {what} step {w.step}", own,
                                           "--remote", URL], other.dir)
                            out.append(rr)
                            note_land(w, rr)
                pt = path_tokens(d)
                r = w.sh.run(f"modes-land-{what}",
                             [M, "land", "--agent", u.name, "--intent",
                              f"fuzz modes {what} step {w.step}", ws.name,
                              "--remote", URL], u.dir)
                out.append(r)
                note_land(w, r)
                w.bump("modes_" + what)
                if r.rc in APPLIED:
                    w.submit(ws, pt, f"modes {what} on {path}")
                # A mode change must never cost the file its BYTES -- but only where the
                # operation did not deliberately remove them. `delete_exe` unlinks the
                # file and `make_link`/`link_to_file` replace its content on purpose, so
                # those tokens are retired the way apply_edit retires a deletion;
                # asserting they survive accused Mochi of losing bytes the fixture had
                # asked it to drop.
                if before_bytes:
                    toks = tokens_in(before_bytes)
                    if toks:
                        if what in ("delete_exe", "make_link", "link_to_file"):
                            w.retire(toks, f"the fixture's own modes {what} on {path}")
                        else:
                            w.submit(ws, {path: toks},
                                     f"bytes under a modes {what}")
                # and a fresh checkout must agree with what the core decided
                nws = f"m{u.idx + 1}s{w.step}"
                rn = w.sh.run("modes-checkout", [M, "workspace", "new", nws, "--base",
                                                 "head", "--remote", URL], u.dir)
                out.append(rn)
                if rn.rc == 0:
                    u.workspaces[nws] = Ws(nws, u.idx)
                    check_modes_applied(w, u, nws, rn)

    elif kind == "cove_round":
        # Make sure n workspaces exist in project two, one per user where possible.
        want = op["n"]
        crew: list[tuple[User, str]] = []
        for i in range(want):
            who = w.users[(op["user"] + i) % len(w.users)]
            d2 = who.dir / "p2"
            d2.mkdir(parents=True, exist_ok=True)
            wsn = f"c{who.idx + 1}s{w.step}i{i}"
            r = w.sh.run(f"cove-wsnew-{i}", [M, "workspace", "new", wsn, "--base",
                                             "head", "--remote", w.url2], d2,
                         timeout=600)
            out.append(r)
            if r.rc == 0:
                who.p2_workspaces.append(wsn)
                crew.append((who, wsn))
        if crew:
            # each edits a path; half the rounds put them all on the SAME path
            tokens: set[str] = set()
            for i, (who, wsn) in enumerate(crew):
                path = op["paths"][0] if op["same"] else op["paths"][i % len(op["paths"])]
                f = who.dir / "p2" / "ws" / wsn / path
                if not f.parent.is_dir():
                    f = who.dir / "p2" / "ws" / wsn / "p2only.txt"
                    f.parent.mkdir(parents=True, exist_ok=True)
                tok = f"{op['token']}-{i}"
                tokens.add(tok)
                with open(f, "ab") as fh:
                    fh.write(tok.encode() + b"\n")
                (who.dir / "p2" / "ws" / wsn / ".mochi" / "reads").write_text(path + "\n")
            # land them at the same moment, from separate processes
            procs = []
            for who, wsn in crew:
                argv = [M, "land", "--agent", who.name, "--intent",
                        f"fuzz cove round step {w.step}", wsn, "--remote", w.url2]
                procs.append((who, wsn, subprocess.Popen(
                    _scoped(argv, None, None), cwd=str(who.dir / "p2"),
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=w.sh.env)))
            for who, wsn, pr in procs:
                o_, e_ = pr.communicate(timeout=900)
                r = Res(f"cove-land-{who.name}-{wsn}", [], str(who.dir / "p2"),
                        pr.returncode, dec(o_ or b""), dec(e_ or b""), 0.0)
                w.sh.tail.append(r)
                out.append(r)
                w.bump("cove_land_" + ("ok" if r.rc in APPLIED else f"exit_{r.rc}"))
            # then refresh each, which is what the notes tell an agent to do
            for who, wsn in crew:
                r = w.sh.run(f"cove-refresh-{wsn}", [M, "refresh", wsn, "--remote",
                                                     w.url2], who.dir / "p2",
                             timeout=600)
                out.append(r)
                w.bump("cove_refresh_" + ("ok" if r.rc == EXIT_OK
                                          else f"exit_{r.rc}"))
            # no byte a workspace submitted to project two may be in none of its homes
            missing = tokens - p2_homes(w, tokens)
            if missing:
                raise Violation(
                    "P3-no-lost-bytes",
                    f"{len(missing)} token(s) submitted to project two "
                    f"({op['n']} concurrent landings on "
                    f"{'one path' if op['same'] else 'separate paths'}) are in no "
                    f"project-two file, workspace or landed change: "
                    f"{sorted(missing)[:3]}",
                    {"round": op})
            w.bump(f"cove_round_{op['n']}" + ("_same_path" if op["same"] else ""))

    elif kind == "project2":
        # Work in the second project from the same client directory tree, including
        # the case that matters most: the SAME workspace directory pointed at the
        # other project's URL ("cross_remote"), which is how a real agent gets the
        # two confused.
        d2 = u.dir / "p2"
        d2.mkdir(parents=True, exist_ok=True)
        what = op["what"]
        if what == "ws_new":
            r = w.sh.run("p2-wsnew", [M, "workspace", "new", op["ws"], "--base",
                                      "head", "--remote", w.url2], d2)
            out.append(r)
            if r.rc == 0:
                u.p2_workspaces.append(op["ws"])
        elif what == "land" and u.p2_workspaces:
            wsn = u.p2_workspaces[-1]
            f = d2 / "ws" / wsn / "p2only.txt"
            if f.is_file():
                with open(f, "ab") as fh:
                    fh.write(op["token"].encode() + b"\n")
            out.append(w.sh.run("p2-land", [M, "land", "--agent", u.name, "--intent",
                                            f"fuzz project two step {w.step}", wsn,
                                            "--remote", w.url2], d2))
        elif what == "clone":
            cd = u.dir / f"p2clone{w.step}"
            cd.mkdir(parents=True, exist_ok=True)
            r = w.sh.run("p2-clone", [M, "clone", "--full", w.url2, "."], cd)
            out.append(r)
            if r.rc == 0:
                # a clone of project two must hold its content and none of one's
                rl = w.sh.run("p2-clone-show", [M, "show"], cd)
                # What project two's files ARE is a question for project two's store,
                # not for a filename written into this harness: with --p2-seed the
                # project is the imported Cove and has no p2only.txt, which is what
                # hardcoding it cost on the box.
                rs = w.sh.run("p2-own-show", [M, "show"], w.server2)
                if (rl.rc == 0 and rs.rc == 0 and not w.p2_contaminated):
                    want = {x.strip() for x in rs.out.splitlines() if x.strip()}
                    got = {x.strip() for x in rl.out.splitlines() if x.strip()}
                    if want and not want <= got:
                        missing = sorted(want - got)
                        raise Violation(
                            "P7-project-isolation",
                            f"a clone of project two is missing {len(missing)} of its "
                            f"{len(want)} files, first {missing[:3]}",
                            {"clone_show": rl.out[-1500:], "own_show": rs.out[-1500:]})
                objs = cd / ".mochi" / "objects"
                if (objs.is_file() and not w.p2_contaminated
                        and P1_MARK in objs.read_bytes()):
                    raise Violation("P7-project-isolation",
                                    "a clone of project two holds project one's marker")
        elif what == "cross_remote":
            # project ONE's workspace directory, pointed at project TWO's URL: it must
            # refuse or answer about project two, never mix the two stores
            ws = next(iter(u.workspaces), None)
            if ws:
                r = w.sh.run("p2-cross", [M, "workspace", "status", ws, "--json",
                                          "--remote", w.url2], u.dir)
                out.append(r)
                if r.rc == 0 and f'"workspace":"{ws}"' in r.out:
                    # Answering at all is the shape of C27-R-cross-project-land, but it
                    # reads only the local directory and project two's store, so it is
                    # recorded rather than failed; the violation is a wrong-project
                    # LAND, which the next step checks by its effect on the store.
                    w.bump("project2_answered_about_project_one")
                before2 = w.store_bytes(w.server2)
                rl = w.sh.run("p2-cross-land", [M, "land", "--agent", u.name,
                                                "--intent", f"fuzz cross-project "
                                                f"step {w.step}", ws, "--remote",
                                                w.url2], u.dir)
                out.append(rl)
                if rl.rc in APPLIED:
                    after2 = w.store_bytes(w.server2)
                    if any(before2[f] != after2[f] for f in STORE_FILES):
                        w.p2_contaminated = True
                        raise Violation(
                            "P7-project-isolation",
                            f"landing project one's workspace {ws} against project "
                            f"two's URL exited {rl.rc} and changed project two's store",
                            {"reply": rl.text[-3000:]})
                elif "refused:" in rl.text:
                    # C27-R-project-id: the refusal must NAME the identity it compared,
                    # so an agent can tell a real mismatch from a URL spelling. The id
                    # is the store's own (GET /api/project), recorded at workspace new.
                    idf = ws_dir(w, u, ws) / ".mochi" / "project"
                    mine_id = idf.read_text().strip() if idf.is_file() else ""
                    if mine_id:
                        if mine_id not in rl.text:
                            raise Violation(
                                "P7-project-isolation",
                                "a cross-project refusal does not name the workspace's "
                                f"recorded project id ({mine_id[:16]}...)",
                                {"reply": rl.text[-2500:]})
                        w.bump("cross_project_refusal_named_the_id")
                    else:
                        w.bump("cross_project_refusal_by_url_fallback")
        else:
            argv = [M] + (["log", "-n", LOG_ALL] if what == "log" else [what])
            out.append(w.sh.run(f"p2-{what}", argv + ["--remote", w.url2], d2))
        w.bump(f"project2_{what}")

    elif kind == "forge":
        out.extend(check_forge_http(w, op["queries"]))

    elif kind == "sorry_edit":
        # move the obligation queue: prove one away, add one, or rename one
        ws = u.workspaces.get(op.get("ws"))
        if ws:
            d = ws_dir(w, u, ws.name)
            f = d / OBL_PATH
            if f.is_file():
                lines = f.read_bytes().split(b"\n")
                keep = [x for x in lines if x.strip()]
                tok = ("so" + "rry").encode()
                if op["how"] == "prove" and keep:
                    i = op["n"] % len(keep)
                    keep[i] = keep[i].replace(b":= by " + tok, b":= rfl")
                elif op["how"] == "add":
                    for k in range(op["n"]):
                        keep.append(f"theorem s{w.step}x{k} : {w.step} = {w.step}"
                                    f" := by ".encode() + tok)
                else:
                    i = op["n"] % len(keep) if keep else 0
                    if keep:
                        keep[i] = keep[i].replace(b"theorem ",
                                                  f"theorem r{w.step}_".encode(), 1)
                f.write_bytes(b"\n".join(keep) + b"\n")

    elif kind == "fetch_history":
        out.append(w.sh.run(f"fetch-{u.name}", [M, "fetch-history"], u.dir))

    elif kind == "ws_rm":
        ws = u.workspaces.get(op["ws"])
        if ws:
            r = w.sh.run(f"wsrm-{ws.name}", [M, "workspace", "rm", ws.name,
                                             "--remote", URL], u.dir)
            out.append(r)
            if r.rc == 0:
                u.workspaces.pop(ws.name, None)

    # ---- faults ---------------------------------------------------------
    elif kind == "kill_pull":
        if u.cloned:
            r = w.sh.run_and_kill(f"pull-kill-{u.name}", [M, "pull"], u.dir, op["after"])
            out.append(r)

    elif kind == "stale_lock":
        d = u.dir if op.get("where") == "clone" and u.cloned else w.server
        lock = d / ".mochi" / "lock"
        existed = lock.exists()
        if not existed:
            lock.write_text("999999\n")      # a PID that is not running
            w.notes.append(f"step {w.step}: left a stale .mochi/lock in "
                           f"{'clone ' + u.name if d != w.server else 'the server store'}")
            if d == w.server:
                out.append(w.sh.run("after-stale-lock",
                                    [M, "conflicts", "--remote", URL], u.dir))
            else:
                out.append(w.sh.run("after-stale-lock-pull", [M, "pull"], u.dir))
            if lock.exists() and lock.read_text().strip() == "999999":
                lock.unlink()               # we planted it; take it back out

    elif kind == "kill_daemon":
        ws = next(iter(u.workspaces), None)
        if ws and w.daemon_pid:
            argv = [M, "land", "--agent", u.name, "--intent",
                    f"fuzz kill-daemon step {w.step}", ws, "--remote", URL]
            d = ws_dir(w, u, ws)
            pt = path_tokens(d)
            proc = subprocess.Popen(_scoped(argv, None, None), cwd=str(u.dir),
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                    env=w.sh.env)
            time.sleep(op["after"])
            try:
                os.kill(w.daemon_pid, signal.SIGKILL)      # by PID
            except ProcessLookupError:
                pass
            o_, e_ = proc.communicate(timeout=180)
            r = Res(f"land-daemonkill-{ws}", argv, str(u.dir), proc.returncode,
                    dec(o_ or b""), dec(e_ or b""), 0.0, killed=True)
            w.sh.tail.append(r)
            out.append(r)
            w.notes.append(f"step {w.step}: killed mochid (pid {w.daemon_pid}) "
                           f"{op['after']}s into a land; client exit {r.rc}")
            ack = ack_change(r)
            if ack is not None and r.rc in APPLIED:
                w.acked[ack] = f"step {w.step}: land acknowledged just before mochid was killed"
            w.submit(u.workspaces[ws], pt, f"land during a mochid kill, exit {r.rc}")
            w.stop_daemon()
            w.start_daemon()                                # must recover by itself

    elif kind == "lock_while_down":
        # the C27-R-bug-audit bug-1 shape: a stale .mochi/lock on a store nobody holds
        lock = w.server / ".mochi" / "lock"
        w.stop_daemon()
        planted = False
        if not lock.exists():
            lock.write_text("999999\n")
            planted = True
        w.notes.append(f"step {w.step}: left a stale .mochi/lock on the server store "
                       f"while mochid was down (planted={planted})")
        try:
            w.start_daemon()
        except RuntimeError as ex:
            raise Violation("P1-store-loads",
                            f"mochid will not start with a stale .mochi/lock: {ex}",
                            {"lock": lock.read_text() if lock.exists() else ""})
        out.append(w.sh.run("after-lock-down", [M, "conflicts", "--remote", URL], u.dir))
        if planted and lock.exists() and lock.read_text().strip() == "999999":
            lock.unlink()

    elif kind == "fill_disk":
        # Fill the file system the server store lives on, land into it, then free
        # the balloon.  Only ever on a small file system (see guard_small).
        ws = next(iter(u.workspaces), None)
        balloon = w.root / "balloon"
        wrote = 0
        # the append has to be bigger than what is left, or it fits in the last
        # page already allocated to .mochi/objects and never sees ENOSPC
        big = op.get("mb", 2)
        filler = None
        if ws:
            d = ws_dir(w, u, ws)
            if d.is_dir():
                # deliberately NOT tokenised: it is removed again below, and the
                # lost-bytes property must not be told a lie about it
                filler = d / "filler.txt"
                with open(filler, "wb") as f:
                    for i in range(big * 64):
                        f.write(f"filler line {i} ".encode() + b"x" * 16000 + b"\n")
        try:
            with open(balloon, "wb") as f:
                while True:
                    f.write(b"\0" * (1 << 20))
                    wrote += 1 << 20
        except OSError:
            pass
        try:
            free = os.statvfs(w.root).f_bavail * os.statvfs(w.root).f_frsize
            w.notes.append(f"step {w.step}: filled the store's file system "
                           f"({wrote} B balloon, {free} B free)")
            if ws:
                d = ws_dir(w, u, ws)
                pt = path_tokens(d)
                argv = [M, "land", "--agent", u.name,
                        "--intent", f"fuzz full-disk step {w.step}", ws, "--remote", URL]
                r = w.sh.run(f"land-fulldisk-{ws}", argv, u.dir)
                out.append(r)
                if r.rc in APPLIED:
                    w.submit(u.workspaces[ws], pt, f"land on a full disk, exit {r.rc}")
                    ack = ack_change(r)
                    if ack is not None:
                        w.acked[ack] = f"step {w.step}: land acknowledged on a full disk"
        finally:
            if balloon.exists():
                balloon.unlink()
            if filler is not None and filler.exists():
                filler.unlink()
        # the refusal check needs the store readable again, so it runs after the free
        check_refusal_no_effect(w, before, out[-1] if out else Res("none", [], "", 0, "", "", 0.0),
                                "land on a full disk")

    elif kind == "concurrent":
        other = w.users[op["other"]]
        a = next(iter(u.workspaces), None)
        b = next(iter(other.workspaces), None)
        procs = []
        for who, ws in ((u, a), (other, b)):
            if ws is None:
                continue
            argv = [M, "land", "--agent", who.name, "--intent",
                    f"fuzz concurrent step {w.step}", ws, "--remote", URL]
            pre = path_tokens(ws_dir(w, who, ws))
            procs.append((who, ws, pre, subprocess.Popen(
                _scoped(argv, None, None), cwd=str(who.dir),
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=w.sh.env)))
        for who, ws, pre, p in procs:
            o, e = p.communicate(timeout=180)
            r = Res(f"concurrent-land-{who.name}", [], str(who.dir), p.returncode,
                    dec(o or b""), dec(e or b""), 0.0)
            w.sh.tail.append(r)
            out.append(r)
            wsobj = who.workspaces.get(ws)
            if wsobj:
                if r.rc in APPLIED or r.killed:
                    w.submit(wsobj, pre, f"concurrent land exit {r.rc}")
                ack = ack_change(r)
                if ack is not None and r.rc in APPLIED:
                    w.acked[ack] = f"step {w.step}: concurrent land by {who.name}"
                if r.rc in APPLIED:
                    w.retire(wsobj.pending_removals, "concurrent land")
                    wsobj.pending_removals = set()

    return out


def base_files(w: World, n: str) -> dict[str, bytes] | None:
    """The files of landed change `n`, read from the private copy of the store."""
    rls = w.sh.run("base-ls", [w.mochi, "show", "--at", n], w.probe)
    if rls.rc != 0:
        return None
    out: dict[str, bytes] = {}
    for line in rls.out.splitlines():
        q = line.strip()
        if not q:
            continue
        rf = w.sh.run("base-show", [w.mochi, "show", "--at", n, q], w.probe)
        if rf.rc != 0:
            return None
        out[q] = enc(rf.out)
    return out


# Only a reply that says the sides ARE there is making a claim.  A flagged
# land says "Conflicting sides WILL BE in ws/X/.mochi/conflicts/" after a
# refresh, which is a correct instruction, not a promise about now -- and
# `mochi conflicts` prints the same sentence with a literal NAME placeholder.
SIDEDIR = re.compile(r"sides saved in ws/([A-Za-z0-9_.\-]+)/\.mochi/conflicts/")


def check_named_paths(w: World, u: User, r: Res):
    """P2f (C27-R-bug-audit S3): a reply that says it wrote a local directory
    for the agent to read must have made it, and put something in it."""
    for m in SIDEDIR.finditer(r.text):
        ws = m.group(1)
        if ws == "NAME":
            continue
        # Two corrections, both found on the box. A project-two workspace lives under
        # <user>/p2/ws, not <user>/ws; and a cove round's workspaces are spread across
        # SEVERAL users, so the reply being checked need not belong to the op's user.
        # Look wherever a workspace of that name could be, and only call it missing if
        # it is nowhere.
        roots = [ws_dir(w, u, ws), u.dir / "p2" / "ws" / ws]
        for other in w.users:
            roots += [other.dir / "ws" / ws, other.dir / "p2" / "ws" / ws]
        found = [q / ".mochi" / "conflicts" for q in roots
                 if (q / ".mochi" / "conflicts").is_dir()]
        d = found[0] if found else roots[0] / ".mochi" / "conflicts"
        if not d.is_dir() or not any(d.iterdir()):
            raise Violation(
                "P2-reply-names-missing-file",
                f"the reply says conflict sides are in ws/{ws}/.mochi/conflicts/ "
                f"and that directory is {'missing' if not d.is_dir() else 'empty'}",
                {"reply": r.text[-4000:], "dir": str(d)})


def check_diff_vs_status(w: World, u: User, ws: str, rdiff: Res, rstat: Res):
    """P2g: `diff` and `status` must name the same paths."""
    j = rstat.jsonreply()
    if not j or rdiff.rc != 0 or rstat.rc != 0:
        return
    said = set(j.get("changed") or []) | set(j.get("added") or []) | set(j.get("removed") or [])
    shown = set(re.findall(r"(?m)^diff --mochi a/(.*) b/\1$", rdiff.out))
    if shown != said:
        raise Violation("P2-reply-effect",
                        f"`diff {ws}` shows {sorted(shown)} but `status {ws}` says "
                        f"{sorted(said)}",
                        {"diff": rdiff.out[-3000:], "status": rstat.out[-2000:]})


def check_status_reply(w: World, u: User, ws: str, r: Res):
    """P2d: `workspace status --json` agrees with the files on disk.

    The strong half: `changed`, `added` and `removed` must be exactly the
    difference between the workspace's files and its base change's files, which
    is what `wsDiff` is defined to be (spec/Mochi/Impl/Agent/Cli.lean:2563)."""
    j = r.jsonreply()
    if not j or r.rc not in (0, 3, 4):
        return
    d = ws_dir(w, u, ws)
    if not d.is_dir():
        return
    said_clean = j.get("clean")
    listed = set(j.get("changed") or []) | set(j.get("added") or []) | set(j.get("removed") or [])
    if said_clean and listed:
        raise Violation("P2-reply-effect",
                        f"workspace status {ws} says clean and also lists {sorted(listed)}",
                        {"reply": r.out[-3000:]})
    bf = (d / ".mochi" / "base").read_text().strip() if (d / ".mochi" / "base").is_file() else ""
    if not bf.isdigit():
        return                                   # a head base has no single change
    base = base_files(w, bf)
    if base is None:
        return                                   # a conflicted tree has no files to show
    mine = ws_files(d)
    # `mochi show` is byte-exact, trailing newline, NULs, empty files and all
    # (checked), so this is a byte comparison and covers binary files
    changed = {q for q, b in mine.items() if q in base and base[q] != b}
    added = {q for q in mine if q not in base}
    removed = {q for q in base if q not in mine}
    for name, want in (("changed", changed), ("added", added), ("removed", removed)):
        got = set(j.get(name) or [])
        if got != want:
            raise Violation(
                "P2-reply-effect",
                f"workspace status {ws} (base {bf}) says {name}={sorted(got)} but the "
                f"files say {name}={sorted(want)}",
                {"reply": r.out[-3000:], "ws_files": sorted(mine),
                 "base_files": sorted(base)})


def check_resolve_closed(w: World, u: User, ids: list[str], r: Res):
    """P2e: a resolve that exits 0 closed the items it names."""
    if r.rc != EXIT_OK:
        return
    rc_ = w.sh.run("conf-after-res", [w.mochi, "conflicts", "--json", "--all",
                                      "--remote", w.url], u.dir)
    j = rc_.jsonreply()
    if not j:
        return
    still = [i["id"] for i in j.get("items", []) if i.get("id") in ids and i.get("open")]
    if still:
        raise Violation("P2-reply-effect",
                        f"resolve {ids} exited 0 but {still} are still open",
                        {"reply": r.out[-4000:], "conflicts": rc_.out[-6000:]})


# --------------------------------------------------------------------------
# a run
# --------------------------------------------------------------------------

def guard_small(path: str, limit_mb: int = 2048):
    """Refuse to run the disk-filling scenario anywhere but a small file system."""
    os.makedirs(path, exist_ok=True)
    st = os.statvfs(path)
    total_mb = st.f_blocks * st.f_frsize // (1 << 20)
    if total_mb > limit_mb:
        raise SystemExit(
            f"refusing --diskfull: {path} is on a {total_mb} MB file system "
            f"(limit {limit_mb} MB). Use tools/fuzz/diskfull.sh, which makes a "
            f"small tmpfs with bwrap, so nothing real can be filled.")


def allowed(cfg, v: Violation) -> bool:
    """A finding already filed: keep it as a note so the run can go on past it."""
    for pat in getattr(cfg, "allow", ()):
        if re.search(pat, f"{v.prop}: {v.detail}"):
            return True
    return False


def seed_store(rng: random.Random) -> dict[str, bytes]:
    return {
        "f.txt": b"a\nb\nc\n",
        "g.txt": b"g1\ng2\n",
        "d/h.txt": b"h\n",
        "README.md": b"# fuzz fixture " + P1_MARK + b"\n",
        "empty.txt": b"",
        "bin.dat": bytes(range(64)),
        "h\u00e9llo.txt": "héllo\nünïcödé\n".encode(),
        "\u65e5\u672c\u8a9e/\u30d5\u30a1\u30a4\u30eb.txt": "日本語の行\n".encode(),
        "emoji-\U0001f3b2.txt": "🎲🎲\n".encode(),
        "with space.txt": b"spaced\n",
        "f.txt~F1": b"not a conflict side\n",
        LONGNAME: b"long\n",
        "a/b/c/d/e/f/g/deep.txt": b"deep\n",
    }


def obligation_file() -> bytes:
    """The `sorry`s `mochi obligations` reads, assembled so this source file does
    not itself carry the token the Lean text gate forbids."""
    tok = "so" + "rry"
    return "".join(f"theorem {n} : {i} = {i} := by {tok}\n"
                   for i, n in enumerate(["one", "two", "three"], 1)).encode()


def seed_more_changes(w: "World", n: int, fixture: dict[str, bytes]):
    """Land `n` extra changes locally before mochid starts, for a bigger store.

    `mochi snapshot DIR` snapshots DIR as the WHOLE tree, so the stage has to carry
    the fixture forward or the seeding quietly replaces it. It did, in the first
    bigger-store sweep: 400 seeded changes left main holding 40 bland s*.txt files
    and none of the unicode, long, empty, binary or ~F paths the fixture exists for."""
    if n <= 0:
        return
    stage = w.server / "seedstage"
    stage.mkdir(parents=True, exist_ok=True)
    for q, b in fixture.items():
        f = stage / q
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(b)
    for i in range(40):
        (stage / f"s{i}.txt").write_bytes(f"seed file {i}\n".encode())
    for i in range(n):
        f = stage / f"s{i % 40}.txt"
        with open(f, "ab") as fh:
            fh.write(f"seeded line {i}\n".encode())
        r = w.sh.run("seed-change", [w.mochi, "snapshot", "--agent", f"seed{i}",
                                     "--intent", f"seed change {i}", "seedstage"], w.server)
        if r.rc != 0:
            raise RuntimeError(f"seeding change {i} failed: {r.text[:800]}")
    shutil.rmtree(stage, ignore_errors=True)


def do_run(cfg, ops: list[dict] | None = None):
    rng = random.Random(cfg.seed)
    gen = Gen(rng, cfg.faults, getattr(cfg, "diskfull", False),
              getattr(cfg, "obligations", False), getattr(cfg, "churn", False),
              getattr(cfg, "projects", False), getattr(cfg, "diffsizes", False),
              getattr(cfg, "cove", False), getattr(cfg, "modes", False))
    w = World(cfg)
    w.build(cfg.users, seed_store(rng))
    trace: list[dict] = []
    verdict = {"seed": cfg.seed, "users": cfg.users, "faults": cfg.faults,
               "steps_planned": cfg.steps, "outdir": str(w.root),
               "seed_changes": getattr(cfg, "seed_changes", 0),
               "obligations": getattr(cfg, "obligations", False),
               "churn": getattr(cfg, "churn", False),
               "projects": getattr(cfg, "projects", False),
               "diffsizes": getattr(cfg, "diffsizes", False),
               "cove": getattr(cfg, "cove", False),
               "modes": getattr(cfg, "modes", False),
               "p2_seed": getattr(cfg, "p2_seed", None),
               "mochi": w.mochi, "mochid": w.mochid,
               "binary_sha256": w.binary_sha()}
    try:
        replaying = ops is not None
        n = len(ops) if replaying else cfg.steps
        for i in range(n):
            w.step = i + 1
            op = ops[i] if replaying else gen.next_op(w)
            trace.append(op)
            if cfg.verbose:
                print(f"  step {w.step}: {json.dumps(op)}", flush=True)
            try:
                before2 = (w.store_bytes(w.server2) if w.url2 else {})
                w.check_daemon = op["op"] in (
                    "kill_daemon", "lock_while_down", "stale_lock", "fill_disk",
                    "concurrent", "kill_land", "kill_pull", "fsize_land")
                results = do_op(w, op)
                op["_results"] = [{"label": r.label, "rc": r.rc, "killed": r.killed,
                                   "out": r.out[-1500:], "err": r.err[-1500:]}
                                  for r in results]
                for rr in results:
                    check_named_paths(w, w.users[op["user"]], rr)
                check_store_loads(w)
                if w.url2:
                    check_project_isolation(
                        w, op["op"] in ("project2", "cove_round"), before2)
                check_acked_durable(w)
                check_clone_prefix(w)
                check_no_lost_bytes(w)
            except Violation as v:
                if not allowed(cfg, v):
                    raise
                w.allowed.append({"step": w.step, "prop": v.prop, "detail": v.detail,
                                  "op": {k: x for k, x in op.items()
                                         if not k.startswith("_")}})
        verdict["ok"] = True
    except Violation as v:
        verdict["ok"] = False
        verdict["prop"] = v.prop
        verdict["detail"] = v.detail
        verdict["extra"] = v.extra
        verdict["failed_at"] = w.step
    except Exception as e:                       # harness trouble, not a finding
        verdict["ok"] = False
        verdict["prop"] = "HARNESS"
        verdict["detail"] = f"{type(e).__name__}: {e}"
        verdict["failed_at"] = w.step
    finally:
        verdict["trace"] = trace
        verdict["allowed"] = w.allowed
        verdict["coverage"] = w.cover
        verdict["notes"] = w.notes[-200:]
        verdict["tail"] = [{"label": r.label, "argv": r.argv, "cwd": r.cwd, "rc": r.rc,
                            "killed": r.killed, "out": r.out[-1200:], "err": r.err[-1200:]}
                           for r in w.sh.tail]
        w.stop_daemon()
        w.stop_daemon2()
    return verdict


def replay_ops(cfg, ops):
    return do_run(cfg, ops=[{k: v for k, v in o.items() if not k.startswith("_")}
                            for o in ops])


def shrink(cfg, ops, target_prop):
    """Delete-ops ddmin: keep the smallest op list that still fails the same way."""
    best = [{k: v for k, v in o.items() if not k.startswith("_")} for o in ops]
    gran = max(2, len(best))
    rounds = 0
    while len(best) > 1 and rounds < 60:
        chunk = max(1, len(best) // gran)
        reduced = False
        i = 0
        while i < len(best):
            cand = best[:i] + best[i + chunk:]
            if not cand:
                i += chunk
                continue
            rounds += 1
            cfg.outdir = f"{cfg.outdir_base}/shrink-{rounds}"
            v = replay_ops(cfg, cand)
            print(f"    shrink try {rounds}: {len(cand)} ops -> "
                  f"{'FAIL ' + str(v.get('prop')) if not v['ok'] else 'ok'}", flush=True)
            if not v["ok"] and v.get("prop") == target_prop:
                best = cand
                reduced = True
            else:
                i += chunk
        if not reduced:
            if gran >= len(best):
                break
            gran = min(len(best), gran * 2)
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run", "replay", "shrink", "sweep"])
    ap.add_argument("trace", nargs="?")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--steps", type=int, default=40)
    ap.add_argument("--users", type=int, default=3)
    ap.add_argument("--faults", type=int, default=1)
    ap.add_argument("--port", type=int, default=0)
    ap.add_argument("--mochi", default=str((HERE / "../../spec/.lake/build/bin/mochi").resolve()))
    ap.add_argument("--mochid", default=str((HERE / "../../spec/.lake/build/bin/mochid").resolve()))
    ap.add_argument("--outdir", default=None)
    ap.add_argument("--trace-dir", default=None,
                    help="where the trace JSON goes (default: the output directory); "
                         "point it off a small file system when using --diskfull")
    ap.add_argument("--out", default=None)
    ap.add_argument("--from", dest="frm", type=int, default=1)
    ap.add_argument("--to", type=int, default=20)
    ap.add_argument("-v", "--verbose", action="store_true")
    ap.add_argument("--allow", action="append", default=[],
                    help="regex over 'PROP: detail' of a finding already filed; "
                         "matching violations become notes so the run continues")
    ap.add_argument("--seed-changes", type=int, default=0,
                    help="land this many extra changes locally before serving, for a "
                         "bigger store (400 changes over 40 files costs ~7 s)")
    ap.add_argument("--diff-sizes", action="store_true",
                    help="make real-sized landings the dominant operation: diffs of "
                         "1 to 50 files, 1 to 200 lines each, with the outcome counted "
                         "per size so a size-dependent failure names its own size")
    ap.add_argument("--modes", action="store_true",
                    help="make file modes the dominant operation (C27-R-modes): the "
                         "executable bit, symlinks, renames and deletes of both, "
                         "concurrent disagreeing mode changes, and a mogi export "
                         "round-trip")
    ap.add_argument("--p2-seed", default=None,
                    help="seed the second project from this directory's .mochi (for "
                         "example .worker/c27-fuzz/cove/store256, the imported Cove), "
                         "so the workload runs against real content")
    ap.add_argument("--cove", action="store_true",
                    help="drive the FULL workflow against the second project: rounds of "
                         "2-4 concurrent landings from separate workspaces with a "
                         "refresh of each afterwards. Implies --projects")
    ap.add_argument("--projects", action="store_true",
                    help="serve a SECOND project from its own store and daemon, the "
                         "way the box runs `cove` beside `mochi`, and check that "
                         "nothing done to one reaches the other (P7)")
    ap.add_argument("--churn", action="store_true",
                    help="make the remove-then-re-create and rename-then-rename-back "
                         "family the dominant operation: one agent holds an unlanded "
                         "edit at a path while another replaces the file at it. Both "
                         "refresh byte-loss findings came from this family")
    ap.add_argument("--obligations", action="store_true",
                    help="seed a .lean file of `sorry`s so `mochi obligations` is "
                         "non-empty, and generate obligations/claim/release. NOTE: the "
                         "remote Lean text gate then refuses every land and resolve, so "
                         "this mode tests the queue and NOT the landing workflow -- run "
                         "it as its own sweep, never as the only sweep")
    ap.add_argument("--diskfull", action="store_true",
                    help="also generate fill-the-disk faults; only allowed when the "
                         "output directory is on a small file system")
    ap.add_argument("--keep-going", action="store_true",
                    help="sweep: do not stop at the first failing seed")
    a = ap.parse_args()

    base = a.outdir or os.environ.get("FUZZ_OUT") or "/tmp/mochifuzz"
    os.makedirs(base, exist_ok=True)
    tdir = a.trace_dir or os.environ.get("FUZZ_TRACES") or base
    os.makedirs(tdir, exist_ok=True)

    class C:
        pass
    cfg = C()
    cfg.mochi, cfg.mochid = a.mochi, a.mochid
    cfg.users, cfg.steps, cfg.faults = a.users, a.steps, bool(a.faults)
    cfg.verbose = a.verbose
    cfg.outdir_base = base
    cfg.allow = a.allow
    cfg.diskfull = a.diskfull
    cfg.seed_changes = a.seed_changes
    cfg.obligations = a.obligations
    cfg.churn = a.churn
    cfg.projects = a.projects or a.cove
    cfg.cove = a.cove
    cfg.modes = a.modes
    cfg.p2_seed = a.p2_seed
    cfg.diffsizes = a.diff_sizes
    if a.diskfull:
        guard_small(base)

    def port_for(seed):
        return a.port or free_port()

    def report(v, where):
        Path(where).write_text(json.dumps(v, indent=1))
        na = len(v.get("allowed") or [])
        if v["ok"]:
            print(f"PASS seed {v['seed']}: {len(v['trace'])} steps "
                  f"({v['users']} users, faults={v['faults']})"
                  + (f"  [{na} allowed]" if na else ""))
        else:
            print(f"FAIL seed {v['seed']} at step {v.get('failed_at')}: "
                  f"{v.get('prop')}: {v.get('detail')}")
            print(f"  trace: {where}")

    if a.cmd == "run":
        cfg.seed, cfg.port = a.seed, port_for(a.seed)
        cfg.outdir = f"{base}/run-{a.seed}"
        v = do_run(cfg)
        report(v, a.out or f"{tdir}/trace-{a.seed}.json")
        sys.exit(0 if v["ok"] else 1)

    if a.cmd == "sweep":
        bad = 0
        for s in range(a.frm, a.to + 1):
            cfg.seed, cfg.port = s, port_for(s)
            cfg.outdir = f"{base}/run-{s}"
            v = do_run(cfg)
            report(v, f"{tdir}/trace-{s}.json")
            if not v["ok"]:
                bad += 1
                if not a.keep_going:
                    sys.exit(1)
        print(f"sweep {a.frm}..{a.to}: {bad} failing seed(s)")
        sys.exit(1 if bad else 0)

    data = json.loads(Path(a.trace).read_text())
    cfg.seed = data.get("seed", 1)
    cfg.users = data.get("users", a.users)
    cfg.faults = data.get("faults", True)
    cfg.seed_changes = data.get("seed_changes", 0)
    cfg.obligations = data.get("obligations", False)
    cfg.churn = data.get("churn", False)
    cfg.projects = data.get("projects", False)
    cfg.diffsizes = data.get("diffsizes", False)
    cfg.cove = data.get("cove", False)
    cfg.modes = data.get("modes", False)
    cfg.p2_seed = data.get("p2_seed")
    cfg.port = port_for(cfg.seed)

    if a.cmd == "replay":
        cfg.outdir = f"{base}/replay-{cfg.seed}"
        v = replay_ops(cfg, data["trace"])
        report(v, a.out or f"{base}/replay-{cfg.seed}.json")
        sys.exit(0 if v["ok"] else 1)

    if a.cmd == "shrink":
        target = data.get("prop")
        print(f"shrinking {len(data['trace'])} ops, target {target}")
        mini = shrink(cfg, data["trace"], target)
        cfg.outdir = f"{base}/min-{cfg.seed}"
        v = replay_ops(cfg, mini)
        out = a.out or f"{base}/min-{cfg.seed}.json"
        report(v, out)
        print(f"minimal: {len(mini)} ops -> {out}")
        sys.exit(0 if v["ok"] else 1)


if __name__ == "__main__":
    main()
