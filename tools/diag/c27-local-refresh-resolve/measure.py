#!/usr/bin/env python3
"""Force complete local/daemon commands on private cold full-history copies.

Fixture preparation is separate from measurement. No measured local directory
is ever served. Source workspaces and the immutable input stores are untouched.
"""
import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import socket
import subprocess
import time

ROOT = Path(__file__).resolve().parents[3]


def environment():
    env = dict(os.environ, LEAN_NUM_THREADS="6", PYTHONDONTWRITEBYTECODE="1",
               MOCHI_DISK_FLOOR="1G", MOCHI_AUTO_UPGRADE="0")
    for key in ("MOCHI_REMOTE", "MOCHI_TOKEN", "MOCHI_HOT", "MOCHI_MAPPED",
                "MOCHI_FOOTPRINT", "MOCHID_FOOTPRINT", "MOCHI_LEANFACTS"):
        env.pop(key, None)
    return env


def copy(source, dest):
    subprocess.run(["cp", "-a", "--reflink=auto", str(source), str(dest)], check=True)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def raw_copy(source, dest):
    (dest / ".mochi").mkdir(parents=True)
    for name in ("objects", "log", "events.jsonl"):
        path = source / ".mochi" / name
        if path.exists():
            copy(path, dest / ".mochi" / name)
    (dest / ".mochi/remote").write_text("https://mochi.kirancodes.me\n")


def cli(binary, store, words, url=None, expected=(0,)):
    args = [str(binary), *words] + (["--remote", url] if url else [])
    result = subprocess.run(args, cwd=store, env=environment(), capture_output=True, timeout=600)
    assert result.returncode in expected, (words, result.returncode, result.stdout[-800:], result.stderr[-800:])
    return result


def rss(pid):
    try:
        for line in Path(f"/proc/{pid}/status").read_text().splitlines():
            if line.startswith("VmRSS:"):
                return int(line.split()[1])
    except (OSError, ValueError):
        pass
    return 0


@contextlib.contextmanager
def daemon(binary, store, log, mapped=True):
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    args = [str(binary), "serve", "--hot", "--plan-in-process", "--port", str(port),
            "--footprint" if mapped else "--no-mapped"]
    start = time.monotonic()
    with log.open("wb") as stream:
        proc = subprocess.Popen(args, cwd=store, env=environment(), stdout=stream,
                                stderr=stream, start_new_session=True)
    try:
        while b"ready on" not in log.read_bytes():
            assert proc.poll() is None and time.monotonic() - start < 600, log.read_text()[-1200:]
            time.sleep(.1)
        yield f"http://127.0.0.1:{port}", dict(boot_s=time.monotonic()-start,
                                             ready_rss_kib=rss(proc.pid), mapped=mapped,
                                             pid=proc.pid, argv=args[1:])
    finally:
        if proc.poll() is None:
            os.killpg(proc.pid, signal.SIGTERM)
        try:
            proc.wait(timeout=10)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
        assert proc.poll() is not None, "fixture daemon was not reaped"


def prepare(args):
    args.out.mkdir(parents=True, exist_ok=False)
    # Both fixtures descend from the same unmodified full production prefix.
    setup = args.out / "refresh-setup"
    raw_copy(args.history, setup)
    with daemon(args.mochid, setup, args.out / "setup-daemon.log", mapped=False) as (url, boot):
        cli(args.mochi, setup, ["workspace", "new", "lr-work", "--base", "head"], url)
        readme = setup / "ws/lr-work/README.md"
        readme.write_bytes(readme.read_bytes() + b"\nprivate preserved refresh edit\n")
        cli(args.mochi, setup, ["workspace", "new", "lr-seed", "--base", "head"], url)
        probe = "c27-local-refresh-resolve-probe.txt"
        assert not (setup / "ws/lr-seed" / probe).exists()
        (setup / "ws/lr-seed" / probe).write_text("base resolve probe\n")
        cli(args.mochi, setup, ["land", "--intent", "private fixture seed", "lr-seed", "--json"], url)
        for name in ("resolve-alice", "resolve-bob"):
            cli(args.mochi, setup, ["workspace", "new", name, "--base", "head"], url)
        (setup / "ws/resolve-alice" / probe).write_text("alice real side\n")
        (setup / "ws/resolve-bob" / probe).write_text("bob real nonempty side\n")
        cli(args.mochi, setup, ["land", "--intent", "private alice side", "resolve-alice", "--json"], url)
        # Refresh advances over two clean changes and must retain a real edit.
        refresh = args.out / "refresh"
        raw_copy(setup, refresh)
        (refresh / "ws").mkdir()
        copy(setup / "ws/lr-work", refresh / "ws/lr-work")
        (refresh / "command.json").write_text(json.dumps(["refresh", "lr-work", "--json"]) + "\n")
        bob = json.loads(cli(args.mochi, setup, ["land", "--intent", "private bob side",
                         "resolve-bob", "--json"], url, (3,)).stdout)
        backup = args.out / "before-setup-refresh"
        copy(setup / "ws/resolve-bob", backup)
        cli(args.mochi, setup, ["refresh", "resolve-bob", "--json"], url, (0, 3, 4))
        d = subprocess.run(["diff", "-r", "--brief", str(backup), str(setup/"ws/resolve-bob")],
                           capture_output=True)
        assert d.returncode in (0, 1), d.stderr
        (args.out/"setup-refresh.diff").write_bytes(d.stdout)
        (setup / "ws/resolve-bob" / probe).write_text("alice real side\nbob real nonempty side\nmerged private resolve\n")
        conflicts = json.loads(cli(args.mochi, setup, ["conflicts", "--json"], url, (4,)).stdout)
        ids = [i["id"] for i in conflicts["items"] if i["open"] and
               (i.get("path") == probe or i["id"] == f'L{bob["change"]}')]
        assert any(i.startswith("F") for i in ids) and f'L{bob["change"]}' in ids, conflicts
        resolve = args.out / "resolve"
        raw_copy(setup, resolve)
        (resolve / "ws").mkdir()
        copy(setup / "ws/resolve-bob", resolve / "ws/resolve-bob")
        (resolve / "command.json").write_text(json.dumps([
            "resolve", *ids, "--workspace", "resolve-bob", "--intent",
            "private cold local resolve", "--json"]) + "\n")
    meta = {"setup_daemon_stopped_reaped": True, "setup_boot": boot,
            "fixtures": {name: {"hashes": {n: digest(args.out/name/".mochi"/n)
                                            for n in ("objects", "log")},
                                 "files": sum(1 for p in (args.out/name/"ws").rglob("*")
                                              if p.is_file() and ".mochi" not in p.parts)}
                         for name in ("refresh", "resolve")}}
    (args.out / "fixtures.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(meta), flush=True)


def measure(args):
    args.out.mkdir(parents=True, exist_ok=False)
    store = args.out / "store"
    copy(args.fixture, store)
    assert not (store / ".mochi/footprint").exists()
    assert not (store / ".mochi-flags").exists()
    words = json.loads((store / "command.json").read_text())
    before = {n: digest(store / ".mochi" / n) for n in ("objects", "log")}
    # Every refresh has an untouched complete checkout backup, even in scratch.
    copy(store / "ws", args.out / "before-ws")
    report = dict(command=words, binary=str(args.mochi), binary_sha256=digest(args.mochi),
                  input_sha256=before, fresh_footprint=True, local=not args.mochid,
                  daemon_running=bool(args.mochid), timeout_s=args.timeout,
                  local_rr_override=environment().get("MOCHI_LOCAL_RR"),
                  loadavg_start=os.getloadavg())

    def run(url=None, daemon_pid=None):
        # Same frozen project at a fresh loopback address; retain input metadata.
        argv = [str(args.mochi), *words] + (["--remote", url, "--project-override"] if url else [])
        report["same_project_url_override"] = bool(url)
        if args.time:
            # Let GNU time outlive the timeout, so a capped run still reports
            # kernel CPU time and peak RSS. The outer watchdog remains a fallback.
            argv = [str(args.time), "-f", "%e %U %S %M %x", "-o", str(args.out/"time.txt"),
                    "timeout", "-k", "5s", str(args.timeout), *argv]
        def limit():
            resource.setrlimit(resource.RLIMIT_AS, (args.address_mib * 1024**2,) * 2)
        start = time.monotonic()
        peak = 0
        capped = False
        with (args.out/"stdout").open("wb") as out, (args.out/"stderr").open("wb") as err:
            proc = subprocess.Popen(argv, cwd=store, env=environment(), stdout=out, stderr=err,
                                    start_new_session=True, preexec_fn=limit)
            while proc.poll() is None:
                if daemon_pid is not None:
                    report["daemon"]["sampled_request_peak_kib"] = max(
                        report["daemon"].get("sampled_request_peak_kib", 0), rss(daemon_pid))
                # Only this process tree is sampled or signalled.
                todo = [proc.pid]
                while todo:
                    pid = todo.pop()
                    peak = max(peak, rss(pid))
                    try:
                        todo.extend(map(int, Path(f"/proc/{pid}/task/{pid}/children").read_text().split()))
                    except OSError:
                        pass
                if time.monotonic()-start > args.timeout + (10 if args.time else 0) or peak > args.rss_mib*1024:
                    capped = True
                    os.killpg(proc.pid, signal.SIGTERM)
                    break
                time.sleep(.1)
            try:
                code = proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                code = proc.wait()
        capped = capped or bool(args.time and code in (124, 137))
        report.update(elapsed_s=time.monotonic()-start, exit=code, capped=capped,
                      sampled_peak_kib=peak, address_mib=args.address_mib, rss_mib=args.rss_mib)
        timer = args.out/"time.txt"
        if timer.exists() and timer.read_text().splitlines():
            fields = timer.read_text().splitlines()[-1].split()
            if len(fields) == 5:
                report["gnu_time"] = fields
    if args.mochid:
        with daemon(args.mochid, store, args.out/"daemon.log",
                    mapped=args.daemon_mode == "mapped") as (url, boot):
            report["daemon"] = boot
            report["daemon_binary_sha256"] = digest(args.mochid)
            run(url, boot["pid"])
        report["daemon_stopped_reaped"] = True
    else:
        run()
    diff = subprocess.run(["diff", "-r", "--brief", str(args.out/"before-ws"), str(store/"ws")],
                          capture_output=True)
    assert diff.returncode in (0, 1), diff.stderr
    (args.out/"workspace.diff").write_bytes(diff.stdout)
    report["backup_diff_exit"] = diff.returncode
    if words[0] == "refresh":
        assert (args.out/"before-ws/lr-work/README.md").read_bytes() == (
            store/"ws/lr-work/README.md").read_bytes(), "refresh lost the real unlanded edit"
    if words[0] == "resolve" and not report["capped"] and report["exit"] == 0:
        reply = json.loads((args.out/"stdout").read_bytes())
        assert reply["ok"] and set(reply["resolved"]) == set(words[1:words.index("--workspace")])
        rel = "ws/resolve-bob/c27-local-refresh-resolve-probe.txt"
        assert (store/rel).read_bytes() == (args.out/"before-ws"/Path(rel).relative_to("ws")).read_bytes()
        assert all(digest(store/".mochi"/n) != before[n] for n in ("objects", "log"))
        report["real_resolve_checked"] = True
    report["loadavg_end"] = os.getloadavg()
    report["output_sha256"] = {n: digest(store/".mochi"/n) for n in ("objects", "log")}
    (args.out/"result.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="mode", required=True)
    p = subs.add_parser("prepare")
    for name in ("mochi", "mochid", "history", "out"):
        p.add_argument(name, type=Path)
    p = subs.add_parser("run")
    for name in ("mochi", "fixture", "out"):
        p.add_argument(name, type=Path)
    p.add_argument("--mochid", type=Path)
    p.add_argument("--daemon-mode", choices=("loaded", "mapped"), default="loaded")
    p.add_argument("--time", type=Path)
    p.add_argument("--timeout", type=float, default=180)
    p.add_argument("--address-mib", type=int, default=24576)
    p.add_argument("--rss-mib", type=int, default=8192)
    args = parser.parse_args()
    for k, v in vars(args).items():
        if isinstance(v, Path):
            setattr(args, k, v.resolve())
    (prepare if args.mode == "prepare" else measure)(args)


if __name__ == "__main__":
    main()
