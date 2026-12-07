#!/usr/bin/env python3
"""Claude Code PreToolUse hook for E1 runs (installed root-owned in /etc/mochi-evals).

Arm C (Mochi, no git): refuses any Bash command that runs git (git, /usr/bin/git,
`command git`, `env git`, `xargs git`, `sh -c "git ..."`, ...) and logs a git_attempt
event when E1_RUN is set. Every arm: refuses edits to the guard itself, to Claude
settings, and (arm C) to Mochi's store internals (.mochi/objects, .mochi/log), so an
agent cannot switch the guard off or forge history. Exit 2 blocks the call and shows
the reason to the agent. Usage in settings: vcs_guard.py <ARM>.
"""
import json, os, re, subprocess, sys

ARM = sys.argv[1] if len(sys.argv) > 1 else "C"
try:
    ev = json.load(sys.stdin)
except Exception:  # fail closed: an unreadable call is refused, never let through
    print("experiment guard: could not read the tool call", file=sys.stderr); sys.exit(2)
tool, inp = ev.get("tool_name", ""), ev.get("tool_input", {}) or {}

GIT = re.compile(r"""(^|[\s;&|(){}`'"=])(\S*/)?git(\s|$|[;&|)`'"])""")
PROTECTED = re.compile(r"(/etc/mochi-evals|\.claude/settings|/\.mochi/(objects|log)\b)")

def block(msg, event=None):
    if event and os.environ.get("E1_RUN"):
        here = os.path.dirname(os.path.realpath(__file__))
        subprocess.run([sys.executable, os.path.join(here, "runtools.py"), "event", event,
                        "args=" + json.dumps(inp)[:500]], env=os.environ, capture_output=True)
    print(msg, file=sys.stderr)
    sys.exit(2)

if tool == "Bash":
    cmd = inp.get("command", "")
    if ARM == "C" and GIT.search(cmd):
        block("git is not available in this run. This repository is a Mochi repository: "
              "use the mochi commands from your instructions instead.", "git_attempt")
    if PROTECTED.search(cmd) and re.search(r"(>|\btee\b|\bsed\s+-i|\brm\b|\bmv\b|\bcp\b|\bchmod\b|\btruncate\b|\bdd\b)", cmd):
        block("That path is part of the experiment setup and cannot be changed.")
elif tool in ("Edit", "Write", "MultiEdit", "NotebookEdit"):
    if PROTECTED.search(inp.get("file_path", "") or inp.get("notebook_path", "")):
        block("That path is part of the experiment setup and cannot be changed.")
sys.exit(0)
