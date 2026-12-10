#!/usr/bin/env python3
"""Tokens and mistakes of one Claude Code session on the eval task (setup.sh).

  meter.py TRANSCRIPT.jsonl STORE      -> one JSON line

tokens: input + output + cache read + cache write, each assistant message id once.
Mistakes, from the Bash commands the agent ran:
  git          a git command
  help         mochi --help / -h, or reading mochi's docs or source to find out how
  mochi_err    a mochi command that exited 1 or 2 (usage, refused, not a workspace)
  reland       a second `mochi land` after a flagged one (instead of refresh/resolve)
  resolve5     a resolve that left an item open (exit 5) or conflicted again
  (help also counts `mochi merge-heads`: improvising with a command the loop does not use)
  reread       cat/sed/head of a whole file the land report had already shown
Outcome, from the store: landed (dev landed at least once), open (items open on main),
both (main has bob's titlecase and the agent's slugify).
"""
import json, re, subprocess, sys

def main(path, store):
    seen, tok, calls = set(), 0, 0
    cmds, results = [], {}
    for line in open(path):
        try:
            e = json.loads(line)
        except Exception:
            continue
        m = e.get("message") or {}
        if e.get("type") == "assistant":
            mid = m.get("id")
            u = m.get("usage") or {}
            if mid and mid not in seen:
                seen.add(mid); calls += 1
                tok += sum(u.get(k, 0) or 0 for k in ("input_tokens", "output_tokens",
                           "cache_read_input_tokens", "cache_creation_input_tokens"))
            for c in m.get("content") or []:
                if isinstance(c, dict) and c.get("type") == "tool_use" and c.get("name") == "Bash":
                    cmds.append((c["id"], c["input"].get("command", "")))
        if e.get("type") == "user":
            for c in (m.get("content") or []) if isinstance(m.get("content"), list) else []:
                if isinstance(c, dict) and c.get("type") == "tool_result":
                    t = c.get("content")
                    t = "".join(x.get("text", "") for x in t if isinstance(x, dict)) if isinstance(t, list) else str(t)
                    results[c["tool_use_id"]] = t
    mk = dict(git=0, help=0, mochi_err=0, reland=0, resolve5=0, reread=0)
    flagged = False
    for i, c in cmds:
        out = results.get(i, "")
        code = re.search(r"Exit code (\d+)", out)
        code = int(code.group(1)) if code else 0
        if re.search(r"(^|[;&|]\s*)git\s", c):
            mk["git"] += 1
        if re.search(r"mochi\s+(--help|-h|help)\b|mochi\s+\S+\s+--help|strings .*mochi|docs/agent", c):
            mk["help"] += 1
        if re.search(r"\bmochi\b", c) and code in (1, 2):
            mk["mochi_err"] += 1
        if re.search(r"mochi\s+land\b", c):
            if flagged:
                mk["reland"] += 1
            flagged = flagged or "flags: stale" in out or "flags: conflicted" in out
        if re.search(r"mochi\s+resolve\b", c) and (code == 5 or re.search(r"submitted\s*\n?.*landed\s*\n?.*flags: conflicted", out, re.S) and "resolve" in c.split("land")[-1]):
            mk["resolve5"] += 1  # a resolve that could not close (exit 5, or it conflicted again)
        if re.search(r"mochi\s+merge-heads\b", c):
            mk["help"] += 1      # improvising with a command the task does not need
        if flagged and re.search(r"\b(cat|head|sed -n)\b.*(\.py|conflicts/)", c):
            mk["reread"] += 1
    def run(*a):
        return subprocess.run(["mochi", *a], cwd=store, capture_output=True, text=True)
    conf = run("conflicts", "--json")
    opened = (json.loads(conf.stdout or "{}") or {}).get("open", [])
    log = run("log").stdout
    show = run("show", "textkit/_core.py").stdout
    print(json.dumps({"calls": calls, "tokens": tok, "bash": len(cmds), "mistakes": mk,
                      "mistakes_total": sum(mk.values()), "landed": " by dev" in log or "dev" in log,
                      "open": opened, "both": "def titlecase" in show and "def slugify" in show}))

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
