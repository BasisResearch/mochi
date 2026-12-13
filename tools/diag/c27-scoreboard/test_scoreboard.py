"""End-to-end regression for the benchmark, including its conflict lifecycle.

Run with C27_MOCHI, C27_MOCHID and C27_GNU_TIME pointing at built executables.
Uses only pytest's temporary directory and a private loopback daemon.
"""

import json
import os
from pathlib import Path
import subprocess
import sys

import pytest
from report import render
from scoreboard import verify_equal


def test_directory_symlink_compares_blob_bytes_and_reports_mode(tmp_path: Path) -> None:
    left, right = tmp_path / "mochi", tmp_path / "git"
    for root in (left, right):
        (root / "target").mkdir(parents=True)
        (root / "target/file").write_text("same content\n")
    (left / "link").write_text("target")
    (right / "link").symlink_to("target", target_is_directory=True)
    checks: list[str] = []
    verify_equal(left, right, "symlink fixture", checks)
    assert checks[0] == "symlink fixture: 2 files, identical SHA256"
    assert "MODE MISMATCH (1): link: regular/symlink" in checks[1]


@pytest.fixture
def binaries() -> tuple[Path, Path, Path]:
    values = tuple(
        os.environ.get(name) for name in ("C27_MOCHI", "C27_MOCHID", "C27_GNU_TIME")
    )
    if not all(values):
        pytest.skip("set C27_MOCHI, C27_MOCHID and C27_GNU_TIME")
    mochi, mochid, timer = (
        Path(value).resolve(strict=True) for value in values if value is not None
    )
    return mochi, mochid, timer


@pytest.mark.parametrize("stage", ("all", "writes"))
def test_completed_commands_and_conflict_lifecycle(
    tmp_path: Path,
    binaries: tuple[Path, Path, Path],
    stage: str,
) -> None:
    mochi, mochid, timer = binaries
    seed = tmp_path / "seed"
    seed.mkdir()
    source = tmp_path / "source"
    git_source = tmp_path / "git-source"
    for root in (source, git_source):
        (root / "kitty").mkdir(parents=True)

    def run(command: list[str], cwd: Path) -> None:
        subprocess.run(command, cwd=cwd, check=True, capture_output=True)

    run([str(mochi), "init"], seed)
    run(["git", "init", "-q", "-b", "cove"], git_source)
    for number in range(3):
        for root in (source, git_source):
            (root / "kitty/screen.c").write_text(f"line {number}\nunchanged\n")
        run(
            [
                str(mochi),
                "snapshot",
                "--agent",
                "setup",
                "--intent",
                f"commit {number}",
                str(source),
            ],
            seed,
        )
        run(["git", "add", "."], git_source)
        run(
            [
                "git",
                "-c",
                "user.name=Benchmark",
                "-c",
                "user.email=c27@example.invalid",
                "commit",
                "-qm",
                f"commit {number}",
            ],
            git_source,
        )
    origin = tmp_path / "origin.git"
    run(["git", "clone", "--bare", str(git_source), str(origin)], tmp_path)
    out = tmp_path / "run"
    script = Path(__file__).with_name("scoreboard.py")
    command = [
        sys.executable,
        str(script),
        "--mochi",
        str(mochi),
        "--mochid",
        str(mochid),
        "--seed",
        str(seed),
        "--git-seed",
        str(origin),
        "--out",
        str(out),
        "--gnu-time",
        str(timer),
        "--repeats",
        "2",
        "--timeout",
        "120",
        "--daemon-arg=--hot",
        "--stage",
        stage,
    ]
    if stage == "all" and mochi.with_name("mread").is_file():
        command.append("--warm-mirror")
    run(command, tmp_path)
    rows = json.loads((out / "samples.json").read_text())
    measured = [row for row in rows if row["phase"] == "measure"]
    expected = {
        "clone",
        "pull",
        "status",
        "log",
        "show",
        "blame",
        "workspace-new",
        "land",
        "refresh",
        "resolve",
        "conflicts",
    }
    if stage == "writes":
        expected = {"land", "pull", "refresh", "resolve", "conflicts"}
    for system in ("mochi", "git"):
        assert expected <= {
            row["operation"] for row in measured if row["system"] == system
        }
    assert all(
        row["accepted_exit"] and row["wall_s"] > 0 and row["client_peak_kib"] > 0
        for row in measured
    )
    assert json.loads((out / "seed-unchanged.json").read_text())["unchanged"]
    checks = json.loads((out / "checks.json").read_text())
    assert (
        "same-line conflict created in both systems, listed, resolved, no open items"
        in checks
    )
    assert any("refreshed local edit" in check for check in checks)


def test_failed_fast_command_is_not_a_win(tmp_path: Path) -> None:
    rows = [
        {
            "operation": "show",
            "phase": "measure",
            "system": system,
            "wall_s": seconds,
            "client_peak_kib": 1000,
            "daemon_memory": None,
            "returncode": code,
            "accepted_exit": code == 0,
        }
        for system, seconds, code in (("mochi", 0.001, 1), ("git", 0.1, 0))
    ]
    (tmp_path / "samples.json").write_text(json.dumps(rows))
    result = render([tmp_path])
    assert "Mochi exit 1" in result
    assert "no successful time ratio" in result
    saved = tmp_path / "saved.json"
    saved.write_text(json.dumps({"runs": [{"samples": rows}]}))
    assert render([saved]) == result


def test_mixed_results_keep_the_failure_and_use_successful_time(tmp_path: Path) -> None:
    rows = [
        {
            "operation": "conflicts",
            "phase": "measure",
            "system": system,
            "wall_s": seconds,
            "client_peak_kib": 1000,
            "daemon_memory": None,
            "returncode": code,
            "accepted_exit": accepted,
        }
        for system, seconds, code, accepted in (
            ("mochi", 0.001, 0, False),
            ("mochi", 1.0, 4, True),
            ("git", 0.1, 0, True),
        )
    ]
    (tmp_path / "samples.json").write_text(json.dumps(rows))
    result = render([tmp_path])
    assert "1.000000 (+1 failed)" in result
    assert "failure; successes 10.00×" in result
