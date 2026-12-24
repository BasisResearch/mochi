#!/usr/bin/env python3
"""Select and check out a numbered deployment revision; never publish a merge."""
import argparse
from datetime import datetime
import json
import os
from pathlib import Path
import subprocess
import sys

VERSION = "mochi deploy numbered selector 3"


def positive(n):
    return type(n) is int and n > 0


def orphaned_check(row, superseded=False):
    """Only a current checker may make a progress row hide a completed verdict."""
    if row.get("checking") is not True:
        return False
    # The statement checker holds its single-writer lock across all retries.
    # A later history row means it has finished or abandoned this check.
    if superseded:
        return True
    try:
        result = subprocess.run(
            ["systemctl", "show", "mochi-statements@mochi.service", "--timestamp=unix",
             "--property=ActiveState", "--property=ExecMainStartTimestamp"],
            capture_output=True, text=True, timeout=5)
        if result.returncode:
            return False
        state = dict(line.split("=", 1) for line in result.stdout.splitlines() if "=" in line)
        if state.get("ActiveState") in ("inactive", "failed"):
            return True
        if state.get("ActiveState") not in ("active", "activating", "deactivating", "reloading"):
            return False
        start = state.get("ExecMainStartTimestamp", "")
        if not start.startswith("@") or not start[1:].isdecimal():
            return False
        if not isinstance(row.get("checked"), str):
            return False
        checked = datetime.fromisoformat(row["checked"].replace("Z", "+00:00"))
        # Progress timestamps have second precision; keep a conservative margin.
        return checked.tzinfo is not None and checked.timestamp() + 1 < int(start[1:])
    except (OSError, ValueError, TypeError, KeyError, subprocess.TimeoutExpired):
        return False


def suite_verdicts(path):
    """Revision -> the newest FINISHED suite verdict ROW for that revision.

    A separate file from the statement page on purpose. `mochi.json` and
    `mochi-heads.json` are written by the statement checker; a second writer on either
    would need a lock and could lose rows, and the two verdicts have different cadences
    (a suite run is tens of minutes; a statement check is minutes) and different retention
    needs. One writer per file keeps both honest.

    `running` rows are not verdicts. A row that records a check which did not FINISH
    (exit 5, or the deadline's 124) carries ok=False, so it refuses here -- the suite has
    not vouched for the revision, which is the only question this asks.
    """
    if not path.exists():
        return {}
    rows = json.loads(path.read_text())
    if not isinstance(rows, list):
        raise ValueError("suite verdict history is not a list")
    out = {}
    for row in rows:
        if not isinstance(row, dict):
            raise ValueError("invalid suite verdict row")
        if positive(row.get("at")) and not row.get("running") and isinstance(row.get("ok"), bool):
            out[row["at"]] = row
    return out


def choose(changes, verdicts, requested=None):
    graph = {}
    main = []
    for row in changes:
        number, deps = row.get("id"), row.get("deps")
        if (not positive(number) or number in graph or not isinstance(deps, list)
                or not all(positive(d) for d in deps) or type(row.get("landed")) is not bool):
            raise ValueError("invalid change graph in the clone's log")
        graph[number] = deps
        if row["landed"]:
            main.append(number)
    if not main:
        raise ValueError("the clone has no landed revision")
    covered, todo = set(), [d for n in main for d in graph[n]]
    while todo:
        number = todo.pop()
        if number not in graph:
            raise ValueError("the clone's log is missing a dependency")
        if number not in covered:
            covered.add(number)
            todo.extend(graph[number])
    heads = sorted(set(main) - covered)
    if not heads:
        raise ValueError("the clone has no valid main frontier")
    latest = {}
    legacy_red = set()
    for index, row in enumerate(verdicts):
        if not isinstance(row, dict):
            raise ValueError("invalid statement verdict row")
        if orphaned_check(row, superseded=index < len(verdicts) - 1):
            continue
        number = row.get("at")
        # Legacy greens cannot certify a forked main. A known legacy RED is
        # still a reason to refuse a sole-head deploy during checker bootstrap.
        if row.get("schema") != 2 and positive(number) and row.get("ok") is False:
            legacy_red.add(number)
        # A whole-main green over multiple heads does NOT certify its largest
        # head's numbered snapshot. Legacy self-greens have no schema-2 witness.
        if (row.get("schema") == 2 and positive(number) and number in main
                and row.get("heads") == [number]):
            latest[number] = row
    candidates = [number for number, row in latest.items()
                  if number not in legacy_red and row.get("ok") is True and row.get("checked_at") == number
                  and isinstance(row.get("context"), str) and len(row["context"]) == 64
                  and all(c in "0123456789abcdef" for c in row["context"])]
    if requested is not None:
        if not positive(requested) or requested not in main:
            raise ValueError(f"requested revision {requested} is not landed")
        if heads == [requested]:
            if requested in legacy_red or (requested in latest and latest[requested].get("ok") is not True):
                raise ValueError(f"requested single head {requested} has a red statement verdict")
            return requested, heads, "requested single head"
        if requested not in candidates:
            raise ValueError(f"requested revision {requested} is neither the sole head nor a green numbered revision")
        return requested, heads, "requested green numbered revision"
    if len(heads) == 1:
        number = heads[0]
        if number in legacy_red or (number in latest and latest[number].get("ok") is not True):
            raise ValueError(f"single head {number} has a red statement verdict; refusing deployment")
        return number, heads, "single head"
    if not candidates:
        raise ValueError(f"main has heads {heads} and no green numbered revision; "
                         "publish a checked merge or wait for a numbered green verdict")
    return max(candidates), heads, "newest green numbered revision"


def left_out(changes, number):
    """Landed changes that `number` does not contain: a deploy of it drops their fixes."""
    graph = {row["id"]: row["deps"] for row in changes}
    kept, todo = set(), [number]
    while todo:
        n = todo.pop()
        if n not in kept:
            kept.add(n)
            todo.extend(graph[n])
    return [row for row in changes if row["landed"] and row["id"] not in kept]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", action="version", version=VERSION)
    parser.add_argument("client")
    parser.add_argument("name")
    parser.add_argument("--revision", type=int,
                        help="pin a landed revision; it must be the sole head or have its own green box verdict")
    parser.add_argument("--statements", type=Path,
                        default=Path(os.environ.get("MOCHI_WWW", "/var/www/mochi")) / "statements/mochi.json")
    parser.add_argument("--suite", type=Path,
                        default=Path(os.environ.get("MOCHI_WWW", "/var/www/mochi")) / "statements/mochi-suite.json",
                        help="per-head regression-suite verdicts (mochi-suite-check)")
    parser.add_argument("--force", action="store_true",
                        help="deploy a revision with no passing suite verdict, saying so")
    args = parser.parse_args()
    env = dict(os.environ, MOCHI_AUTO_UPGRADE="0", MOCHI_NO_MIRROR="1")
    for key in ("MOCHI_REMOTE", "MOCHI_EXPECT_LOG_FILE", "MOCHI_JOINED_RECEIPT", "MOCHI_CHECKED_HEAD"):
        env.pop(key, None)
    log = subprocess.run([args.client, "log", "--json", "--mapped"], env=env,
                         capture_output=True, text=True, check=True)
    changes = json.loads(log.stdout)["changes"]
    verdicts = json.loads(args.statements.read_text()) if args.statements.exists() else []
    if not isinstance(verdicts, list):
        raise ValueError("statement verdict history is not a list")
    number, heads, reason = choose(changes, verdicts, args.revision)
    print(f"deploy revision: {number} ({reason}; actual heads {heads})", file=sys.stderr)
    # THE SUITE GATE. The statement check answers one question -- did a pinned statement's
    # meaning change? -- and the full regression suite answers another. Until now the
    # suite ran only inside the auto-merge's JOIN, and a single head skips the join
    # entirely, so a single-head revision reached production with only the statement check
    # behind it (2050 on 2026-12-23) and the next two had to be gated by running
    # run_all.sh on the box by hand. `mochi-suite-check` now publishes a per-head verdict
    # and this refuses a revision that has no passing one.
    #
    # A MISSING verdict refuses, like a failing one: the suite has simply not vouched for
    # this revision either way, and "no news" was exactly how 2050 got out. --force is for
    # an operator who has decided to deploy anyway, and it SAYS SO on stderr so the
    # journal shows the deploy was forced rather than gated.
    suite = suite_verdicts(args.suite)
    row = suite.get(number)
    if row is None or row.get("ok") is not True:
        if row is None:
            why = "has no suite verdict"
        else:
            # Name the gates. A refusal that only says "the suite failed" sends someone to
            # re-run it by hand, which is the cost this whole change exists to remove.
            named = [g for g in row.get("failed", []) if isinstance(g, str)]
            why = "has a FAILING suite verdict" + (f" ({', '.join(named)})" if named else "")
        if not args.force:
            raise ValueError(
                f"revision {number} {why}; refusing deployment. Run the suite for it "
                f"(systemctl start mochi-suite@mochi.service) or deploy with --force")
        print(f"*** FORCED: revision {number} {why}, deploying anyway", file=sys.stderr)
    for row in left_out(changes, number):
        print(f"*** NOT in this deploy: landed change {row['id']}: {str(row.get('intent', ''))[:100]}",
              file=sys.stderr)
    # A deploy starts with the installed client and a fresh clone. Keep this
    # checkout loaded until the cold mapped workspace-new path is fixed (K8g).
    result = subprocess.run([args.client, "workspace", "new", args.name, "--base", str(number),
                             "--json", "--no-mapped"], env=env, capture_output=True, text=True, check=True)
    reply = json.loads(result.stdout)
    marker = (Path("ws") / args.name / ".mochi/base").read_text().strip()
    if (reply.get("ok") is not True or type(reply.get("base")) is not int
            or reply["base"] != number or marker != str(number)
            or reply.get("conflicted") != []):
        raise ValueError("numbered checkout has wrong provenance or unresolved conflicts; refusing deployment")
    print(number)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"deploy revision: {error}", file=sys.stderr)
        sys.exit(4)
