#!/usr/bin/env python3
"""Claude Code hooks for agents working in a Mochi workspace (docs/agent-skill.md).

  mochi_hook.py session   SessionStart: a few lines of context with only the
                          commands an agent needs, filled in for this workspace.
  mochi_hook.py post      PostToolUse (matcher Bash): after `mochi land`,
                          `mochi resolve` or `mochi refresh` (or a wrapper whose
                          output is their JSON), the compact report and the exact
                          next command, so the agent never re-reads whole files
                          or the docs to act on a flag.

Both print nothing outside a Mochi workspace, never block, and never fail the
tool call. `MOCHI_CMD` overrides how the commands are shown (e.g. `../bin` for
a harness's wrappers); `MOCHI_REMOTE` adds `--remote URL`.
"""
import json, os, pathlib, re, sys


def workspace(cwd):
    """(store root, workspace name, base) if cwd is in a workspace ws/NAME of a store."""
    p = pathlib.Path(cwd).resolve()
    for d in [p] + list(p.parents):
        if (d / ".mochi" / "base").is_file() and d.parent.name == "ws":
            base = (d / ".mochi" / "base").read_text().strip()
            return d.parent.parent, d.name, base
    return None


def cmd(sub):
    """How to show a mochi command for this agent."""
    pre = os.environ.get("MOCHI_CMD")
    remote = os.environ.get("MOCHI_REMOTE")
    s = f"{pre}/{sub}" if pre else f"mochi {sub}"
    return s + (f" --remote {remote}" if remote and not pre else "")


def session(ev):
    w = workspace(ev.get("cwd") or os.getcwd())
    if not w:
        return None
    root, name, base = w
    run = "" if os.environ.get("MOCHI_CMD") else f" (run mochi from {root})"
    return "\n".join([
        f"Mochi workspace `{name}`, based on change {base}{run}. You only need:",
        f"- `{cmd(f'land --intent \"<what>\" {name}')}`: lands, never blocks. Its report lists stale files"
        " (changed on main since you read them) and conflicts, with the changed hunks and both sides inline:"
        " act on those, do not re-read whole files.",
        f"- stale, no conflict: `{cmd(f'refresh {name}')}` (main into this workspace, your edits kept),"
        f" rerun your tests, then `{cmd(f'resolve L<n> --workspace {name}')}`.",
        f"- conflicted: edit the file here to keep both sides, rerun tests, then"
        f" `{cmd(f'resolve F<n> L<n> --workspace {name}')}`.",
        f"- `{cmd('conflicts')}` lists what is still open.",
    ])


def report_of(text):
    """The last JSON object in a command's output that looks like a mochi report."""
    for line in reversed(text.splitlines()):
        line = line.strip()
        if line.startswith("{") and '"ok"' in line:
            try:
                return json.loads(line)
            except Exception:
                continue
    return None


def compact(r, name):
    if not r.get("ok"):
        if "conflicts" in r and "sides" in r:  # a refused refresh
            out = [f"mochi refresh refused: your edits conflict with main in {', '.join(r['conflicts'])}."]
            out += [f"--- {s['path']}: yours -> change {s['change']} ({s['workspace']})\n{s['diff']}" for s in r["sides"]]
            out.append(f"next: `{cmd(f'land --intent \"<what>\" {name}')}`, then resolve the conflict.")
            return "\n".join(out)
        return f"mochi failed: {r.get('error', '')}"
    if "from" in r and "base" in r:  # refresh
        out = [f"mochi refresh: `{name}` is now on change {r['base']} with your edits kept."]
        out += [f"--- {c['path']} changed\n{c['diff']}" for c in r.get("changed", [])]
        if r.get("also_changed"):
            out.append("also changed: " + ", ".join(r["also_changed"]))
        if r.get("open"):
            out.append(f"next: rerun your tests, then `{cmd('resolve ' + ' '.join(r['open']) + f' --workspace {name}')}`.")
        return "\n".join(out)
    if "change" not in r or "flags" not in r:
        return None
    c, flags = r["change"], r["flags"]
    res = r.get("resolved")
    if flags == ["clean"] and not r.get("decl_stale") and (res is None or not r.get("open")):
        return None  # nothing to act on; the plain output says enough
    out = [f"mochi: change {c} landed, flags {' '.join(flags)}."]
    for s in r.get("stale", []):
        out.append(f"stale: {', '.join(s['paths'])} changed by change {s['change']} ({s['workspace']}) after you read them")
    for d in r.get("changed", []):
        out.append(f"--- {d['path']}: your file -> main\n{d['diff']}")
    for s in r.get("sides", []):
        out.append(f"--- {s['path']} conflict: your side -> change {s['change']} ({s['workspace']})\n{s['diff']}")
    if res is not None and r.get("open"):
        out.append(f"still open: {' '.join(r['open'])} (`{cmd('conflicts')}` says why)")
    elif r.get("conflicts"):
        out.append(f"next: make `{', '.join(r['conflicts'])}` here keep both sides (hunks above), rerun tests,"
                   f" then `{cmd(f'resolve L{c} --workspace {name}')}` with the F<n> ids from `{cmd('conflicts')}`;"
                   f" or `handoff` it.")
    elif "stale" in flags:
        out.append(f"next: `{cmd(f'refresh {name}')}`, rerun your tests, then `{cmd(f'resolve L{c} --workspace {name}')}`.")
    return "\n".join(out)


def post(ev):
    if ev.get("tool_name") != "Bash":
        return None
    command = (ev.get("tool_input") or {}).get("command", "")
    if not re.search(r"(mochi|bin/)\s*(land|resolve|refresh)\b", command):
        return None
    resp = ev.get("tool_response") or {}
    text = resp.get("stdout", "") if isinstance(resp, dict) else str(resp)
    r = report_of(text)
    if r is None:
        return None
    w = workspace(ev.get("cwd") or os.getcwd())
    name = r.get("workspace") or (w[1] if w else "WS")
    return compact(r, name)


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    try:
        ev = json.load(sys.stdin)
    except Exception:
        ev = {}
    try:
        ctx = session(ev) if mode == "session" else post(ev) if mode == "post" else None
    except Exception:
        ctx = None
    if ctx:
        event = "SessionStart" if mode == "session" else "PostToolUse"
        print(json.dumps({"hookSpecificOutput": {"hookEventName": event, "additionalContext": ctx}}))


if __name__ == "__main__":
    main()
