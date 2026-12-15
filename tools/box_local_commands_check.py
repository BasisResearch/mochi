#!/usr/bin/env python3
"""Every local mochi command a box script runs must be declared.

Change 1404 made `mappedLocal` decide for every local command, agent commands
included. Five scripts under tools/site run a local mochi command on /srv/mochi. Four run
`workspace new --base head` -- `mochi-statement-check`, `mochi-build-cache-fill`,
`mochi-lean-versions` and `deploy-from-mochi.sh` -- and the first two sat for
41 minutes after the deploy with no statement verdicts, because on a store that
size the mapped `workspace new` had to flatten the head's live files one at a
time. The fifth, `mochi-github-sync`, runs `log`. The measurements for 1404 were
all taken on a clone with the CLI; nothing said that five scripts run the same
commands on the box, and writing this check is what turned "two units" into
five.

So this is the list, and the gate is that it stays the list: a change to which
reader a local command takes (`mappedLocal`, `mappedBytes`, or any route
`agentMapped` adds) has to be measured against every entry here, on a
production-sized store, before it is deployed.

Usage: tools/box_local_commands_check.py [REPO_ROOT]
Exit 0 clean, 1 if a script runs an undeclared local command, 2 if an entry is
stale (declared but no longer there, so the list is drifting).
"""

import os
import re
import sys

# The agent commands -- the ones `agentMapped` answers, and so the ones a default
# change moves. Reads (`log`, `show`) are here too: they were already mapped by
# size before 1404, but a change to the threshold moves them as well.
COMMANDS = [
    r"workspace\s+new",
    r"workspace\s+status",
    r"\bland\b",
    r"\bresolve\b",
    r"\brefresh\b",
    r"\bconflicts\b",
    r"\blog\b",
    r"\bshow\b",
    r"\bsnapshot\b",
]

# path -> list of (command, why it is safe or what it costs). Keep the reason
# short and factual; it is what the next person reads when they change a default.
DECLARED = {
    "tools/site/mochid/mochi-statement-check": [
        ("workspace new", "on /srv/mochi, every landing: 1404 made this mapped and it stalled; "
                          "fixed by the local wsNewPrefix route (Foot.wsNewLocal)"),
    ],
    "tools/site/mochid/mochi-build-cache-fill": [
        ("workspace new", "on /srv/mochi, every landing: same stall, same fix"),
    ],
    "tools/site/mochid/mochi-lean-versions": [
        ("workspace new", "on /srv/mochi: same shape, not reported stuck but the same command"),
    ],
    "tools/site/mochid/deploy-from-mochi.sh": [
        ("workspace new", "on a fresh clone at deploy time, not the production store"),
    ],
    "tools/site/mochid/mochi-github-sync": [
        ("log", "on /srv/mochi: a read, mapped by size since before 1404 and measured at "
                "11.7 s / 503 MB on the 1,175-landing clone"),
    ],
}

MOCHI = re.compile(r"(?:\$M|\$MOCHI|\$BIN/mochi|\bmochi)\b([^\n|;&]*)")


def scan(root):
    """(path, line number, command) for each local mochi agent command found."""
    found = []
    site = os.path.join(root, "tools", "site")
    for base, _dirs, files in os.walk(site):
        for name in files:
            full = os.path.join(base, name)
            rel = os.path.relpath(full, root)
            try:
                with open(full, "r", encoding="utf-8", errors="replace") as fh:
                    lines = fh.readlines()
            except OSError:
                continue
            for n, line in enumerate(lines, 1):
                s = line.strip()
                if s.startswith("#"):
                    continue
                for m in MOCHI.finditer(line):
                    rest = m.group(1)
                    # a command sent to a server is the daemon's, not a local read
                    if "--remote" in rest:
                        continue
                    for pat in COMMANDS:
                        cm = re.search(r"^\s*" + pat, rest)
                        if cm:
                            found.append((rel, n, " ".join(cm.group(0).split())))
                            break
    return found


def main(argv):
    root = argv[1] if len(argv) > 1 else "."
    found = scan(root)
    if not os.path.isdir(os.path.join(root, "tools", "site")):
        print("box_local_commands_check: no tools/site here", file=sys.stderr)
        return 2

    seen = {}
    for rel, n, cmd in found:
        seen.setdefault(rel, set()).add(cmd)

    bad = []
    for rel in sorted(seen):
        declared = {c for c, _ in DECLARED.get(rel, [])}
        for cmd in sorted(seen[rel]):
            if cmd not in declared:
                bad.append(f"{rel}: runs a local `mochi {cmd}` that is not declared here")

    stale = []
    for rel, entries in DECLARED.items():
        for cmd, _ in entries:
            if cmd not in seen.get(rel, set()):
                stale.append(f"{rel}: declares `mochi {cmd}` but no longer runs it")

    for line in bad:
        print("box_local_commands_check: " + line)
    for line in stale:
        print("box_local_commands_check: " + line)
    if bad:
        print("box_local_commands_check: add it to DECLARED with what it costs, and measure "
              "any default change against it on a production-sized store before deploying")
        return 1
    if stale:
        return 2
    total = sum(len(v) for v in seen.values())
    print(f"box_local_commands_check: ok ({total} local command(s) in "
          f"{len(seen)} box script(s), all declared)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
