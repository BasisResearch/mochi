#!/usr/bin/env python3
"""Select and check out a numbered deployment revision; never publish a merge."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

VERSION = "mochi deploy numbered selector 5"


def positive(n):
    return type(n) is int and n > 0


def suite_verdicts(path):
    """Revision -> the newest FINISHED suite verdict ROW for that revision.

    An incomplete suite cannot supply a new pass.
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


def choose(changes, requested):
    from checked_history import checked_root
    _, number = checked_root(changes)
    if requested is not None and requested != number:
        raise ValueError("requested revision is not the current checked root")
    return number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--version", action="version", version=VERSION)
    parser.add_argument("client")
    parser.add_argument("name")
    parser.add_argument("--revision", type=int,
                        help="require the current checked root to have this number")
    parser.add_argument("--suite", type=Path,
                        default=Path(os.environ.get("MOCHI_WWW", "/var/www/mochi")) / "statements/mochi-suite.json",
                        help="per-head regression-suite verdicts (mochi-suite-check)")
    args = parser.parse_args()
    sys.path.insert(0, str(Path(args.client).resolve().parent))
    env = dict(os.environ, MOCHI_AUTO_UPGRADE="0", MOCHI_NO_MIRROR="1")
    for key in ("MOCHI_REMOTE", "MOCHI_EXPECT_LOG_FILE"):
        env.pop(key, None)
    log = subprocess.run([args.client, "log", "--json"], env=env,
                         capture_output=True, text=True, check=True)
    changes = json.loads(log.stdout)["changes"]
    number = choose(changes, args.revision)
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
        raise ValueError(f"revision {number} {why}; refusing deployment")
    result = subprocess.run([args.client, "workspace", "new", args.name, "--base", str(number),
                             "--json"], env=env, capture_output=True, text=True, check=True)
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
