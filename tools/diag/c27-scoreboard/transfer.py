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

from scoreboard import Config, Daemon, Recorder, copy_store, digest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("mochi", "mochid", "seed", "out", "gnu-time"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--timeout", type=float, default=1900)
    parser.add_argument("--daemon-arg", action="append", default=[])
    args = parser.parse_args()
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


if __name__ == "__main__":
    main()
