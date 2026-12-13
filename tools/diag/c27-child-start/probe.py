#!/usr/bin/env python3
"""Time a planner child against its client command, on a fresh store COPY."""
import argparse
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


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def proc(pid):
    text = Path(f"/proc/{pid}/stat").read_text()
    fields = text[text.rfind(")") + 2:].split()
    status = Path(f"/proc/{pid}/status").read_text().splitlines()
    hwm = next(int(s.split()[1]) for s in status if s.startswith("VmHWM:"))
    return {"start": int(fields[19]) / os.sysconf("SC_CLK_TCK"),
            "cpu": (int(fields[11]) + int(fields[12])) / os.sysconf("SC_CLK_TCK"),
            "rss_kib": int(fields[21]) * os.sysconf("SC_PAGE_SIZE") // 1024, "hwm_kib": hwm}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binary", type=Path)
    ap.add_argument("seed", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--cli", default="mochi")
    ap.add_argument("--command", choices=["conflicts", "refresh", "land"], default="conflicts")
    ap.add_argument("--hard-ms", type=int, default=60000)
    ap.add_argument("--idle-ms", type=int, default=0)
    ap.add_argument("--cold-flags", action="store_true")
    ap.add_argument("--kept", type=Path, help="reuse a kept table; the daemon validates its log prefix")
    args = ap.parse_args()
    binary = args.binary.resolve()
    seed = args.seed.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    store = out / "store"
    (store / ".mochi").mkdir(parents=True)
    clients = out / "clients"
    clients.mkdir()
    for name in ("objects", "log"):
        shutil.copyfile(seed / ".mochi" / name, store / ".mochi" / name)
    before = {n: digest(store / ".mochi" / n) for n in ("objects", "log")}
    result = {"binary_sha256": digest(binary), "before": before, "commands": [], "children": []}
    if args.kept:
        if args.cold_flags:
            ap.error("--kept and --cold-flags are exclusive")
        shutil.copyfile(args.kept, store / ".mochi-flags")
        result["kept_sha256"] = digest(store / ".mochi-flags")
    elif not args.cold_flags:
        t0 = time.clock_gettime(time.CLOCK_BOOTTIME)
        with (out / "flags.log").open("wb") as log:
            subprocess.run([str(binary), "flags-table"], cwd=store, stdout=log, stderr=log, check=True)
        result["flags_table_ms"] = (time.clock_gettime(time.CLOCK_BOOTTIME) - t0) * 1000
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    url = f"http://127.0.0.1:{port}"
    journal = out / "journal.log"
    stopped = threading.Event()
    seen = set()
    peak = {"parent_rss_kib": 0, "child_rss_kib": 0}
    with journal.open("wb") as log:
        started = time.clock_gettime(time.CLOCK_BOOTTIME)
        daemon = subprocess.Popen([str(binary), "serve", "--hot", "--port", str(port),
                                   "--plan-pool", "8", "--land-hard-ms", str(args.hard_ms)],
                                  cwd=store, stdout=log, stderr=log, start_new_session=True)
        (out / "daemon.pid").write_text(str(daemon.pid) + "\n")
        def sample():
            while not stopped.wait(0.02):
                try:
                    parent = proc(daemon.pid)
                    peak["parent_rss_kib"] = max(peak["parent_rss_kib"], parent["hwm_kib"])
                    for task in Path(f"/proc/{daemon.pid}/task").iterdir():
                        for child in (task / "children").read_text().split():
                            info = proc(child)
                            peak["child_rss_kib"] = max(peak["child_rss_kib"], info["hwm_kib"])
                            if child not in seen:
                                seen.add(child)
                                result["children"].append({"pid": int(child), **info,
                                    "after_parent_ms": (info["start"] - parent["start"]) * 1000})
                except (OSError, ValueError):
                    pass
        sampler = threading.Thread(target=sample)
        sampler.start()
        try:
            while True:
                lines = journal.read_text(errors="replace").splitlines()
                ready = next((s for s in lines if s.startswith("mochid: ready")), None)
                if ready:
                    result["ready_log"] = ready
                    result["boot_ready_ms"] = (time.clock_gettime(time.CLOCK_BOOTTIME) - started) * 1000
                    result["boot_ready_process"] = proc(daemon.pid)
                    break
                if daemon.poll() is not None:
                    raise RuntimeError("daemon exited before ready")
                if time.clock_gettime(time.CLOCK_BOOTTIME) - started > 300:
                    raise TimeoutError("boot exceeded 300 seconds")
                time.sleep(0.02)
            def run(label, command):
                t0 = time.clock_gettime(time.CLOCK_BOOTTIME)
                row = {"label": label, "client_start_boottime": t0,
                       "after_exec_ms": (t0 - started) * 1000}
                result["commands"].append(row)
                with (out / f"{label}.log").open("wb") as output:
                    p = subprocess.run([args.cli, *command, "--remote", url], cwd=clients,
                                       stdout=output, stderr=output,
                                       timeout=args.hard_ms / 1000 + 240)
                row.update(returncode=p.returncode, elapsed_ms=(time.clock_gettime(time.CLOCK_BOOTTIME) - t0) * 1000)
            if args.command != "conflicts":
                run("workspace", ["workspace", "new", "probe", "--base", "head"])
                if result["commands"][-1]["returncode"]:
                    raise RuntimeError("workspace creation failed")
            if args.command == "land":
                with (clients / "ws/probe/README.md").open("a") as readme:
                    readme.write("\n<!-- C27 child-start probe: production copy only -->\n")
            time.sleep(args.idle_ms / 1000)
            if args.command == "conflicts":
                run("probe", ["conflicts"])
            elif args.command == "refresh":
                run("probe", ["refresh", "probe"])
            else:
                run("probe", ["land", "--agent", "child-start-probe", "--intent",
                              "Measure planner startup on a production copy", "probe"])
        finally:
            stopped.set()
            sampler.join()
            try:
                os.killpg(daemon.pid, signal.SIGTERM)
                daemon.wait(timeout=5)
            except ProcessLookupError:
                pass
            except subprocess.TimeoutExpired:
                os.killpg(daemon.pid, signal.SIGKILL)
                daemon.wait()
            result["after"] = {n: digest(store / ".mochi" / n) for n in ("objects", "log")}
            result["peak"] = peak
            for child in result["children"]:
                child["after_client_ms"] = [(child["start"] - r["client_start_boottime"]) * 1000
                                             for r in result["commands"]]
            result["attempts"] = [s for s in journal.read_text(errors="replace").splitlines()
                                  if s.startswith("mochid: attempt ")]
            (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
