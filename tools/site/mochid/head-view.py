#!/usr/bin/env python3
"""Select and check out a numbered deployment revision; never publish a merge."""
import argparse
from datetime import datetime
import json
import os
from pathlib import Path
import subprocess
import sys

VERSION = "mochi deploy numbered selector 2"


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
