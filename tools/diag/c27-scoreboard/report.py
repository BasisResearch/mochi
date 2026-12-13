#!/usr/bin/env python3
"""Render the C27-T paired measurements; failed commands never count as wins."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
from statistics import median


OPERATIONS = (
    "clone",
    "clone-head",
    "pull",
    "pull-clean",
    "status",
    "log",
    "show",
    "blame",
    "workspace-new",
    "land",
    "refresh",
    "resolve",
    "conflicts",
    "conflicts-clean",
    "log-mirror",
    "show-mirror",
    "blame-mirror",
)


@dataclass(frozen=True)
class Sample:
    operation: str
    system: str
    phase: str
    wall_s: float
    client_peak_kib: int | None
    accepted_exit: bool
    returncode: int
    daemon_peak_kib: int

    @classmethod
    def decode(cls, value: object) -> "Sample":
        if not isinstance(value, dict):
            raise ValueError("sample must be an object")
        for key in ("operation", "system", "phase"):
            if not isinstance(value.get(key), str):
                raise ValueError(f"sample {key} must be a string")
        wall, rss = value.get("wall_s"), value.get("client_peak_kib")
        accepted, code = value.get("accepted_exit"), value.get("returncode")
        if not isinstance(wall, (int, float)) or wall <= 0:
            raise ValueError("sample wall_s must be positive completed-work time")
        if rss is not None and (not isinstance(rss, int) or rss < 0):
            raise ValueError(
                "sample client_peak_kib must be a nonnegative integer or null"
            )
        if not isinstance(accepted, bool) or not isinstance(code, int):
            raise ValueError("sample exit fields have invalid types")
        memory = value.get("daemon_memory")
        peak = memory.get("tree_peak_rss_kib", 0) if isinstance(memory, dict) else 0
        if not isinstance(peak, int) or peak < 0:
            raise ValueError("sample daemon peak must be a nonnegative integer")
        return cls(
            value["operation"],
            value["system"],
            value["phase"],
            float(wall),
            rss,
            accepted,
            code,
            peak,
        )


def render(paths: list[Path]) -> str:
    grouped: dict[tuple[str, str], list[Sample]] = defaultdict(list)
    for path in paths:
        source = path / "samples.json" if path.is_dir() else path
        rows = json.loads(source.read_text())
        if isinstance(rows, dict):
            runs = rows.get("runs")
            if not isinstance(runs, list):
                raise ValueError("saved scoreboard must contain a runs array")
            combined: list[object] = []
            for run in runs:
                if not isinstance(run, dict) or not isinstance(
                    run.get("samples"), list
                ):
                    raise ValueError("saved run must contain a samples array")
                combined.extend(run["samples"])
            rows = combined
        if not isinstance(rows, list):
            raise ValueError("samples.json must be an array")
        for raw in rows:
            row = Sample.decode(raw)
            if row.phase == "measure":
                grouped[row.operation, row.system].append(row)
    lines = [
        "Wall is the median completed subprocess time; RSS is the maximum kernel peak across samples. "
        "MiB = 2²⁰ bytes. Ratios are Mochi/Git; values above 1 lose. "
        "For mixed outcomes, wall and ratios use successful samples and failed counts stay visible. "
        "RSS includes all attempts. Daemon tree RSS is a sampled sum and double-counts shared fork pages.",
        "",
        "| Operation | n M/G | Mochi wall s | Git wall s | Time × | Client RSS MiB M/G | RSS × | Daemon tree MiB |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    losers: list[str] = []
    for operation in OPERATIONS:
        mochi = grouped.get((operation, "mochi"), [])
        git = grouped.get((operation, "git"), [])
        if not mochi and not git:
            if operation in {
                "clone-head",
                "pull-clean",
                "conflicts-clean",
                "log-mirror",
                "show-mirror",
                "blame-mirror",
            }:
                continue
            lines.append(
                f"| {operation} | 0/0 | not measured | not measured | — | — | — | — |"
            )
            continue
        count = f"{len(mochi)}/{len(git)}"
        failed = any(not row.accepted_exit for row in mochi + git)
        if not mochi or not git or failed:
            details = (
                "; ".join(
                    f"{system} exit {row.returncode} after {row.wall_s:.6f}s"
                    for system, rows in (("Mochi", mochi), ("Git", git))
                    for row in rows
                    if not row.accepted_exit
                )
                or "incomplete pair"
            )
            mt = (
                f"{median(row.wall_s for row in mochi):.6f}"
                if mochi
                else "not measured"
            )
            gt = f"{median(row.wall_s for row in git):.6f}" if git else "not measured"
            mr = max((row.client_peak_kib or 0 for row in mochi), default=0)
            gr = max((row.client_peak_kib or 0 for row in git), default=0)
            daemon = max((row.daemon_peak_kib for row in mochi), default=0)
            rss_ratio = f"{mr / gr:.2f}" if mr and gr else "unresolved"
            if any(not row.accepted_exit for row in mochi):
                mt += " **FAILED**"
            if any(not row.accepted_exit for row in git):
                gt += " **FAILED**"
            successful_mochi = [row for row in mochi if row.accepted_exit]
            successful_git = [row for row in git if row.accepted_exit]
            time_text = "failed/unpaired"
            ratio_note = "no successful time ratio"
            if successful_mochi and successful_git:
                mt = f"{median(row.wall_s for row in successful_mochi):.6f} (+{len(mochi) - len(successful_mochi)} failed)"
                gt = f"{median(row.wall_s for row in successful_git):.6f}"
                ratio = median(row.wall_s for row in successful_mochi) / median(
                    row.wall_s for row in successful_git
                )
                time_text = f"failure; successes {ratio:.2f}×"
                ratio_note = f"successful calls time {ratio:.2f}× (failure retained)"
            lines.append(
                f"| {operation} | {count} | {mt} | {gt} | {time_text} | "
                f"{mr / 1024:.2f}/{gr / 1024:.2f} | {rss_ratio} | {daemon / 1024:.2f} |"
            )
            losers.append(f"{operation}: incomplete/failed ({details}); {ratio_note}")
            continue
        mt = median(row.wall_s for row in mochi)
        gt = median(row.wall_s for row in git)
        mr = max(row.client_peak_kib or 0 for row in mochi)
        gr = max(row.client_peak_kib or 0 for row in git)
        daemon = max(row.daemon_peak_kib for row in mochi)
        time_ratio = mt / gt
        memory_ratio = mr / gr if mr and gr else None
        rss_ratio = f"{memory_ratio:.2f}" if memory_ratio is not None else "unresolved"
        lines.append(
            f"| {operation} | {count} | {mt:.6f} | {gt:.6f} | {time_ratio:.2f} | "
            f"{mr / 1024:.2f}/{gr / 1024:.2f} | {rss_ratio} | {daemon / 1024:.2f} |"
        )
        losses: list[str] = []
        if time_ratio >= 1:
            losses.append(f"time {time_ratio:.2f}×")
        if memory_ratio is not None and memory_ratio >= 1:
            losses.append(f"client RSS {memory_ratio:.2f}×")
        if memory_ratio is None:
            losses.append("client RSS unresolved (zero/missing kernel sample)")
        if losses:
            losers.append(f"{operation}: {', '.join(losses)}")
    lines.extend(
        ("", "Operations where Mochi loses (equality also fails the strict bar):", "")
    )
    lines.extend(f"- {loser}" for loser in losers)
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runs", type=Path, nargs="+")
    options = parser.parse_args()
    print(render(options.runs), end="")


if __name__ == "__main__":
    main()
