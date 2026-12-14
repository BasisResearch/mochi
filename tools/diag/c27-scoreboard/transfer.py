#!/usr/bin/env python3
"""Measure full clone, no-op pull and delta pull using the scoreboard clock/RSS.

Own loopback daemon and mutable data copy only. The input seed is read only.
Run under /tmp/c27s4-footcheck.lock on the shared host. No Git operations.
"""

import argparse
from dataclasses import asdict
from datetime import UTC, datetime
import json
from pathlib import Path
from collections.abc import Callable
import shutil

from scoreboard import Config, Daemon, Recorder, copy_store, digest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("mochi", "mochid", "seed", "out", "gnu-time"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--timeout", type=float, default=1900)
    parser.add_argument("--daemon-arg", action="append", default=[])
    parser.add_argument("--clone-only", action="store_true")
    parser.add_argument("--baseline-client", type=Path)
    parser.add_argument("--clone-samples", type=int, default=3)
    args = parser.parse_args()
    if args.baseline_client and not args.clone_only:
        parser.error("--baseline-client requires --clone-only")
    if args.clone_samples < 1:
        parser.error("--clone-samples must be positive")
    seed, out = args.seed.resolve(strict=True), args.out.resolve()
    if out.is_relative_to(seed):
        parser.error("OUT must be outside the read-only seed")
    out.mkdir(parents=True, exist_ok=False)
    # Config.git_seed is unused: this transfer diagnostic never invokes Git.
    config = Config(
        args.mochi.resolve(strict=True),
        args.mochid.resolve(strict=True),
        seed,
        seed,
        out,
        args.gnu_time.resolve(strict=True),
        1,
        args.timeout,
        tuple(args.daemon_arg),
        False,
        "transfer",
        frozenset(),
    )
    original = {name: digest(seed / ".mochi" / name) for name in ("objects", "log")}
    (out / "identity.json").write_text(
        json.dumps(
            {
                "started_utc": datetime.now(UTC).isoformat(),
                "mochi_sha256": digest(config.mochi),
                "baseline_mochi_sha256": digest(args.baseline_client.resolve(strict=True)) if args.baseline_client else None,
                "mochid_sha256": digest(config.mochid),
                "harness_sha256": digest(Path(__file__)),
                "seed": original,
                "daemon_args": config.daemon_args,
                "clock": "perf_counter_ns around GNU-time subprocess; blocking wait; regular-file stdout",
            },
            indent=2,
        )
        + "\n"
    )
    copy_store(seed, out / "store")
    recorder = Recorder(config)
    clients = out / "clients"
    clients.mkdir()
    checks: list[str] = []
    mismatches = 0
    completed = False
    try:
        with Daemon(recorder, out / "store") as daemon:
            mochi, url = str(config.mochi), daemon.url
            receiver = clients / "clone"

            def same_store(label: str) -> None:
                nonlocal mismatches
                for name in ("objects", "log"):
                    equal = digest(receiver / ".mochi" / name) == digest(
                        daemon.store / ".mochi" / name
                    )
                    mismatches += int(not equal)
                    checks.append(
                        f"{label}: {name}: {'identical SHA256' if equal else 'MISMATCH'}"
                    )

            recorder.run(
                "clone", "mochi", [mochi, "clone", url, str(receiver)], clients
            )
            same_store("clone")
            if args.baseline_client:
                before = args.baseline_client.resolve(strict=True)
                for sample in range(args.clone_samples):
                    # Alternate order, keep one daemon and exact immutable
                    # input, force each whole process, and verify every result.
                    arms = [("before", str(before)), ("after", mochi)]
                    if sample % 2:
                        arms.reverse()
                    for arm, binary in arms:
                        receiver = clients / f"clone-{arm}-{sample}"
                        recorder.run(f"clone-{arm}-{sample}", "mochi",
                                     [binary, "clone", url, str(receiver)], clients)
                        same_store(f"clone-{arm}-{sample}")
                        shutil.rmtree(receiver)  # own disposable data; retain hashes/results
            if args.clone_only:
                completed = True
            else:
                transfer_delta(recorder, mochi, url, receiver, clients, same_store, checks)
                completed = True
    finally:
        mismatches += int(not completed)
        unchanged = original == {
            name: digest(seed / ".mochi" / name) for name in original
        }
        mismatches += int(not unchanged)
        checks.append(f"read-only seed unchanged: {unchanged}")
        (out / "checks.json").write_text(json.dumps(checks, indent=2) + "\n")
        (out / "result.json").write_text(
            json.dumps(
                {"mismatches": mismatches, "checks": checks, "config": asdict(config)},
                default=str,
                indent=2,
            )
            + "\n"
        )
    print(f"mismatches {mismatches}", flush=True)
    if mismatches:
        raise SystemExit(1)


def transfer_delta(recorder: Recorder, mochi: str, url: str, receiver: Path,
                   clients: Path, same_store: Callable[[str], None], checks: list[str]) -> None:
    recorder.run("pull-clean", "mochi", [mochi, "pull", url], receiver)
    same_store("no-op pull")
    recorder.run(
        "workspace-delta",
        "mochi",
        [mochi, "workspace", "new", "delta", "--base", "head", "--remote", url],
        clients,
        phase="setup",
    )
    (clients / "ws/delta/C27-transfer.txt").write_text("C27 transfer delta\n")
    recorder.run(
        "land-delta",
        "mochi",
        [
            mochi,
            "land",
            "--agent",
            "c27-transfer",
            "--intent",
            "C27 transfer delta",
            "delta",
            "--remote",
            url,
        ],
        clients,
        phase="setup",
    )
    recorder.run("pull", "mochi", [mochi, "pull", url], receiver)
    same_store("delta pull")
    assert not (receiver / ".mochi/dirty").exists()
    checks.append("no dirty marker after acknowledged delta")


if __name__ == "__main__":
    main()
