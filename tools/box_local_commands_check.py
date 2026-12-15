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

# path -> list of (command, store state, why it is safe or what it costs).
#
# `state` is the thing a default change has to be measured against, and the thing
# the first version of this check left out. It is one of:
#   "live"  -- the project's own store, which mochid holds the lock on for its
#              whole life, and whose .mochi/footprint the daemon keeps current
#              (Shell.FlatBoot.publish, change 1455)
#   "copy"  -- a fresh copy made by mochi-project-env's snapshot(), which copies
#              .mochi/log, .mochi/objects, .mochi/events.jsonl and .mochi-flags
#              and NOT .mochi/footprint, so a command run there builds every
#              table from scratch, every run
#   "clone" -- a clone taken over the read endpoint at deploy time
#   "remote"-- not local at all: asked of a daemon over --remote
#
# A local command on a "copy" of a production-sized store is the expensive case
# and this check says so, because that is what nobody looked at: 1404's
# measurements were on a clone whose footprint a daemon had already published,
# and mochi-statement-check and mochi-build-cache-fill run in a copy that has
# none. Measured on a 1,175-landing clone in exactly that state, a local
# `workspace new --base head` was still running after ten minutes; the same
# command asked of the daemon with --remote is 12.7 s cold and 6.8 s warm.
DECLARED = {
    "tools/site/mochid/mochi-statement-check": [
        ("workspace new", "copy", "COLD EVERY RUN: snapshot() leaves no .mochi/footprint, so the "
                                  "client builds every table from scratch. Over ten minutes on a "
                                  "1,175-landing store. Ask the daemon instead (--remote $PORT): "
                                  "12.7 s cold, 6.8 s warm, measured."),
    ],
    "tools/site/mochid/mochi-build-cache-fill": [
        ("workspace new", "copy", "COLD EVERY RUN: same as mochi-statement-check, same fix"),
    ],
    "tools/site/mochid/mochi-lean-versions": [
        ("workspace new", "copy", "COLD EVERY RUN: same as mochi-statement-check, same fix"),
    ],
    "tools/site/mochid/deploy-from-mochi.sh": [
        ("workspace new", "clone", "a throwaway clone at deploy time, taken over the read "
                                   "endpoint; once per deploy, not per landing"),
    ],
    "tools/site/mochid/mochi-github-sync": [
        ("log", "copy", "a read in a snapshot copy: builds the mapped tables cold too, but a "
                        "read is 11.7 s / 503 MB on the 1,175-landing clone"),
    ],
}

# Commands that take the store lock, so they cannot run on a "live" store at all:
# mochid holds it for its whole life and Main.lean refuses rather than race it
# (`busyWrite`). `workspace new` takes it unconditionally as of the workspace-ID
# serialisation guard, whether or not it would otherwise write.
LOCKING = {"workspace new", "land", "resolve", "refresh", "snapshot"}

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
    cold = []
    for rel in sorted(seen):
        entries = DECLARED.get(rel, [])
        declared = {c for c, _, _ in entries}
        for cmd, state, _why in entries:
            if state == "live" and cmd in LOCKING:
                bad.append(f"{rel}: `mochi {cmd}` is declared against a LIVE store, but it takes "
                           f"the store lock and mochid holds that for its whole life, so it is "
                           f"refused outright -- ask the daemon with --remote instead")
            if state == "copy":
                cold.append(f"{rel}: `mochi {cmd}` runs in a snapshot COPY, which has no "
                            f".mochi/footprint, so it builds every table from scratch each run")
        for cmd in sorted(seen[rel]):
            if cmd not in declared:
                bad.append(f"{rel}: runs a local `mochi {cmd}` that is not declared here")

    stale = []
    for rel, entries in DECLARED.items():
        for cmd, _state, _why in entries:
            if cmd not in seen.get(rel, set()):
                stale.append(f"{rel}: declares `mochi {cmd}` but no longer runs it")

    for line in cold:
        print("box_local_commands_check: note: " + line)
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
    states = {}
    for entries in DECLARED.values():
        for _c, st, _w in entries:
            states[st] = states.get(st, 0) + 1
    shape = ", ".join(f"{n} {k}" for k, n in sorted(states.items()))
    print(f"box_local_commands_check: ok ({total} local command(s) in "
          f"{len(seen)} box script(s), all declared with their store state: {shape})")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
