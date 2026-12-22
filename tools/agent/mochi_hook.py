#!/usr/bin/env python3
"""Hooks for agents in a Mochi workspace, shared by Claude Code, Codex and
OpenCode (docs/agent-skill.md). Each mode reads the harness's hook event (JSON
on stdin: cwd, tool_input.command, tool_response, stop_hook_active):

  session  SessionStart: the skill's session block (skill/mochi/SKILL.md,
           between `<!-- session` and `<!-- /session -->`), with the
           workspace's name filled in. Nothing outside a workspace.
  pre      PreToolUse on shell commands: refuses `git` inside a Mochi workspace
           or store (exit 2, the reason on stderr), naming the mochi command.
  post     PostToolUse polls a tracked conflict. On shell commands: after a flagged `mochi land` or
           `resolve`, or a `refresh`, the one next command with its ids filled
           in. The report itself already carries the hunks; this adds nothing
           else, and nothing after a clean landing or any other command.
  stop     Stop: if the workspace has edits that are not landed, blocks the
           stop once with the land command (never twice in a row).

`--plain` (for OpenCode's plugin) prints plain text instead of the Claude/Codex
JSON. Every mode prints nothing outside Mochi and never fails the tool call,
except `pre`, which exits 2 to refuse. `MOCHI_CMD` shows the commands as a
harness's wrappers (e.g. `../bin` gives `../bin/land`).
"""
import json, os, pathlib, re, shlex, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
SKIP_DIRS = {".mochi", ".lake", ".git", "__pycache__", "node_modules", ".pytest_cache", "build", "target", ".venv"}


def workspace(cwd):
    """(store root, workspace name) if cwd is inside a workspace ws/NAME."""
    p = pathlib.Path(cwd).resolve()
    for d in [p] + list(p.parents):
        if (d / ".git").exists():
            return None
        if (d / ".mochi" / "base").is_file() and d.parent.name == "ws":
            return d.parent.parent, d.name
    return None


def store_root(cwd):
    """A directory holding Mochi workspaces (ws/*/.mochi/base) or a store, at or above cwd."""
    p = pathlib.Path(cwd).resolve()
    for d in [p] + list(p.parents):
        if (d / ".git").exists():
            return None
        if (d / ".mochi").is_dir() and not (d / ".mochi" / "base").exists():
            return d
        ws = d / "ws"
        if ws.is_dir():
            try:
                if any((w / ".mochi" / "base").is_file() for w in ws.iterdir()):
                    return d
            except OSError:
                pass
    return None


def cmd(sub):
    pre = os.environ.get("MOCHI_CMD")
    return f"{pre}/{sub}" if pre else f"mochi {sub}"


def show(text):
    """Commands as the agent should type them (MOCHI_CMD wrappers)."""
    pre = os.environ.get("MOCHI_CMD")
    if not pre:
        return text
    return re.sub(r"\bmochi (workspace status|land|refresh|resolve|conflicts)", lambda m: f"{pre}/{m.group(1).split()[-1]}", text)


def skill_path():
    for p in (HERE / "skill" / "mochi" / "SKILL.md", HERE / "SKILL.md"):
        if p.is_file():
            return p
    return None


def session_block():
    p = skill_path()
    if not p:
        return None
    m = re.search(r"<!-- session[^>]*-->\n(.*?)<!-- /session -->", p.read_text(), re.S)
    return m.group(1).strip() if m else None


# ---- session ----

def session(ev):
    w = workspace(ev.get("cwd") or os.getcwd())
    block = session_block()
    if w and os.environ.get("MOCHI_COORDINATE") == "1" and os.environ.get("MOCHI_CMD"):
        return (f"After a conflicted landing in {w[1]}, stay here. Check that the hook claimed the group "
                "before editing. Use ../bin/refresh and ../bin/resolve with the claimed IDs. "
                "If contended, wait or work independently. Keep edits and check reconciliation on closure.")
    if not w or not block:
        return None
    return show(block.replace("NAME", w[1]))


# ---- pre: no git in Mochi ----

GIT = re.compile(r"(?:^|[;&|(`{]|\$\(|\b(?:then|do|else|xargs|time|exec|sudo|command)\b)\s*(?:\w+=\S*\s+)*git(?=\s|$)")
GIT_OK = re.compile(r"git\s+(?:-C\s|--version|help\b|diff\s+--no-index|config\s+--global)")


def targets(cwd, command):
    """cwd and every `cd DIR` in the command, as paths."""
    out = [pathlib.Path(cwd)]
    for m in re.finditer(r"(?:^|[;&|(]\s*)cd\s+(\"[^\"]+\"|'[^']+'|[^\s;&|)]+)", command):
        d = os.path.expanduser(m.group(1).strip("\"'"))
        out.append((pathlib.Path(cwd) / d) if not os.path.isabs(d) else pathlib.Path(d))
    return out


def pre(ev):
    command = shell_command(ev)
    if not command or not GIT.search(command):
        return None
    if all(GIT_OK.match(command[m.end() - 3:]) for m in GIT.finditer(command)):
        return None
    for t in targets(ev.get("cwd") or os.getcwd(), command):
        w = workspace(t) if t.exists() else None
        root = store_root(t) if t.exists() else None
        if w or root:
            name = w[1] if w else "NAME"
            return show(
                f"Refused: {'Mochi workspace `' + name + '`' if w else 'this Mochi store'} is not a git repository; Mochi replaces git here. "
                f"status/diff: `mochi workspace status {name}`. commit+push: `mochi land --intent \"<what>\" {name}`. "
                f"log/show: `mochi log`, `mochi show PATH`. merge/rebase onto main: `mochi refresh {name}`. "
                "See the mochi skill.")
    return None


# ---- post: the next command after a flagged report ----

def shell_command(ev):
    ti = ev.get("tool_input") or {}
    c = ti.get("command", "") if isinstance(ti, dict) else ""
    if isinstance(c, list):
        c = " ".join(map(str, c))
    return c if isinstance(c, str) else ""


def output_of(ev):
    r = ev.get("tool_response")
    if isinstance(r, dict):
        return "\n".join(str(r.get(k, "")) for k in ("stdout", "output", "stderr") if r.get(k))
    return str(r or "")


def json_report(text):
    for line in reversed(text.splitlines()):
        line = line.strip()
        if line.startswith("{") and '"ok"' in line:
            try:
                return json.loads(line)
            except Exception:
                continue
    return None


def open_ids(root, name):
    """The open items this workspace's resolve must name, from `mochi conflicts --json` run as the
    agent would (the workspace's remote): every open conflicted file (a resolve names each conflict
    of its base) and this workspace's own open landings, not other agents'."""
    try:
        r = subprocess.run(["mochi", "conflicts", "--json"], cwd=root / "ws" / name, capture_output=True,
                           text=True, timeout=25)
        items = (json_report(r.stdout) or {}).get("items") or []
    except Exception:
        return None
    return [i["id"] for i in items if i.get("open") and
            (i["id"].startswith("F") or i.get("workspace") == name)]


# Only the opt-in coordinated harness automatically claims a direct, flagged landing.
# Keep one seed per working workspace. Poll its expanded group, never all open files.
def coord_cmd(name, action, seed):
    return f"{shlex.quote(os.environ.get('MOCHI_COORD_BIN', 'mochi'))} conflict {action} {seed} --workspace {shlex.quote(name)} --json"


def conflict_status(ws, seed, claim=False):
    try:
        p = subprocess.run([os.environ.get("MOCHI_COORD_BIN", "mochi"), "conflict", "claim" if claim else "status",
                            seed, "--workspace", ws.name, "--json"], cwd=ws, capture_output=True,
                           timeout=4, text=True)
        report = json.loads(p.stdout)
        if report.get("status") in {"open", "contended", "expired", "already_resolved", "unknown", "claimed"}:
            return report
    except (OSError, ValueError, subprocess.TimeoutExpired, AttributeError):
        pass
    return None


def valid_id(x):
    return isinstance(x, str) and re.fullmatch("[FL][0-9]+", x)


def watch_file(ws):
    return ws / ".mochi" / "agent-watch.json"


def notice(ws, seed=None, action=None, claim=False):
    path = watch_file(ws)
    try:
        old = json.loads(path.read_text())
    except (OSError, ValueError):
        old = {}
    if not seed:
        if not isinstance(old, dict) or not valid_id(old.get("seed")):
            return None
        seed = old["seed"]
    report = conflict_status(ws, seed, claim)
    if not report:
        # An old binary has no status command. Never infer closure from a failed poll.
        if claim:
            return f"Claim unavailable. Keep edits. Check `{coord_cmd(ws.name, 'status', seed)}` or arrange one resolver on legacy clients."
        if old and action:
            return "Conflict status unavailable. Keep edits and recheck ownership before resolving."
        return None
    status = report["status"]
    ids = sorted(x for x in report.get("ids", []) if valid_id(x))
    owner = report.get("owner")
    mine = owner == ws.name
    other = status == "contended" or (owner and not mine)
    key = dict(seed=seed, ids=ids, status="open" if status == "claimed" else status, owner=owner)
    if status == "already_resolved":
        change = report.get("resolved_by")
        rec = report.get("reconciliation")
        preserved = (report.get("ok") is True and type(change) is int and report.get("remaining") == []
                     and isinstance(rec, list) and rec
                     and all(r.get("status") == "preserved" for r in rec))
        key.update(change=change, preserved=bool(preserved))
        by = f" by change {change}" if type(change) is int else ""
        msg = f"{seed} already resolved{by}. Stop duplicate work and keep local edits. "
        if preserved:
            msg += "Preserved. Verify the combined result before stopping."
        else:
            problems = sorted({r.get("status") for r in rec or [] if r.get("status") in ("missing", "uncertain")})
            what = ", ".join(problems) or "unverified"
            msg += (f"Check {what} work and remaining IDs with "
                    f"`{coord_cmd(ws.name, 'inspect', seed)}`. Recover any missing edits before finishing.")
    elif status == "unknown":
        msg = f"{seed} unknown. Keep edits and verify the ID and store. Do not infer success."
    elif status == "contended" and mine:
        msg = f"{seed} ownership changed. Keep edits and check the active lease before proceeding."
    elif other:
        who = owner if isinstance(owner, str) and re.fullmatch(r"[\w.-]+", owner) else "another worker"
        msg = (f"{seed} held by {who}. Pause duplicate edits. Keep your files. "
               f"Work independently or run `{coord_cmd(ws.name, 'wait', seed)} --timeout 30`.")
    elif action == "release":
        path.unlink(missing_ok=True)
        return "Released. Keep your edits and hand off any unfinished work."
    elif mine and ids:
        prefix = os.environ.get("MOCHI_CMD")
        refresh = cmd("refresh") if prefix else f"mochi refresh {shlex.quote(ws.name)}"
        resolve = f"{cmd('resolve')} {' '.join(ids)}" + ("" if prefix else f" --workspace {shlex.quote(ws.name)}")
        msg = (f"Claim held for {' '.join(ids)}. " + ("Now " if action == "refresh" else f"`{refresh}`, ")
               + f"integrate all sides, rerun tests, then `{resolve}`. Renew before expiry.")
    else:
        msg = f"Claim before editing: `{coord_cmd(ws.name, 'claim', seed)}`."
    expiry = report.get("expires_at")
    if mine and type(expiry) is int and expiry - time.time() <= 60:
        key["expiry"] = expiry
        msg += f" Lease near expiry. Run `{coord_cmd(ws.name, 'renew', seed)}` now."
    if old == key and not action:
        return ""
    if status in {"already_resolved", "unknown"}:
        path.unlink(missing_ok=True)
    elif old != key:
        with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as f:
            json.dump(key, f)
        os.replace(f.name, path)
    return msg


def coordinated_post(ev, w):
    command = shell_command(ev)
    ws = w[0] / "ws" / w[1]
    m = re.search(r"(?:mochi\s+|bin/)(land|resolve|refresh|conflict\s+(?:claim|renew|release|status|wait))\b", command)
    if not m:
        return notice(ws) if watch_file(ws).exists() else None
    action = m.group(1).split()[-1]
    text = output_of(ev)
    r = json_report(text) or {}
    seed = None
    if action == "land":
        cm = re.search(r"change (\d+) landed", text)
        change = r.get("change") or (int(cm[1]) if cm else None)
        if type(change) is not int or not ("conflicted" in r.get("flags", []) or re.search(r"flags: .*conflicted", text)):
            return None
        seed = f"L{change}"
    elif action == "refresh":
        if not (r.get("ok") or re.search(r"moved from change|is now on change", text)):
            return None
    else:
        # A committed resolve may omit the resolver's own intent. Recheck the
        # watched landing even for the winner, before retiring the watch.
        ids = re.findall(r"\b[FL][0-9]+\b", command[m.end():])
        if ids and not watch_file(ws).exists():
            seed = ids[0]
    auto = (action == "land" and os.environ.get("MOCHI_COORDINATE") == "1"
            and r.get("workspace") == ws.name and r.get("ok") is True
            and re.match(r"^\s*(?:mochi\s+land|(?:\.\./bin/|[\w./-]+/bin/)land)\b", command)
            and "--remote" not in command and not re.search(r"[;&|\n]", command.strip().removesuffix("2>&1")))
    return notice(ws, seed, action, claim=bool(auto))


def post(ev):
    if os.environ.get("MOCHI_COORDINATE") != "0":
        w = workspace(ev.get("cwd") or os.getcwd())
        if w:
            msg = coordinated_post(ev, w)
            if msg is not None:
                return msg
    return legacy_post(ev)


def legacy_post(ev):
    command = shell_command(ev)
    m = re.search(r"(?:mochi|bin/)\s*(land|resolve|refresh)\b", command)
    if not m:
        return None
    text = output_of(ev)
    cwd = ev.get("cwd") or os.getcwd()
    w = workspace(cwd)
    r = json_report(text) or {}
    name = r.get("workspace") or (w[1] if w else None)
    if not name:
        mw = re.search(r"--workspace\s+(\S+)|\b(?:land|refresh)\s+(?:--?\S+\s+(?:\"[^\"]*\"\s+|\S+\s+)?)*(\S+)", command)
        name = (mw.group(1) or mw.group(2)) if mw else "NAME"
    root = w[0] if w else pathlib.Path(cwd)
    if m.group(1) == "refresh":
        moved = r.get("ok") or re.search(r"\bmoved from change|is now on change", text)
        if moved:
            ids = r.get("open") or []
            if not ids and "conflicted on main" in text:
                ids = open_ids(root, name) or []
            return show(f"next: rerun your tests, then `mochi resolve {' '.join(ids) or 'L<c>'} --workspace {name}`.")
        if r.get("exit") == 3 or "conflict" in text:
            return show(f"next: refresh is refused because your edits conflict with main: `mochi land --intent \"<what>\" {name}`, then resolve the conflict it reports.")
        return None
    flags = r.get("flags") or (re.search(r"flags: (.*)", text).group(1).split(", ") if re.search(r"flags: (.*)", text) else [])
    cm = r.get("change") or (int(re.search(r"change (\d+) landed", text).group(1)) if re.search(r"change (\d+) landed", text) else None)
    if not cm:
        return None
    if any("conflicted" in f for f in flags):
        ids = open_ids(root, name) or []
        mine = [i for i in ids if i.startswith("F")] + [f"L{cm}"]  # this landing, even if conflicts lags
        return show(f"next: `mochi refresh {name}` (each conflicted file then holds one side), write what both sides meant "
                    f"(hunks above; sides in .mochi/conflicts/), rerun the tests, then `mochi resolve {' '.join(mine)} --workspace {name}`.")
    if any("stale" in f for f in flags):
        return show(f"next: `mochi refresh {name}`, rerun the tests, then `mochi resolve L{cm} --workspace {name}`.")
    return None


# ---- stop: land before stopping ----

def edited_since_landing(ws_dir):
    """Cheap filter: a file in the workspace newer than its last landing (.mochi/base)."""
    try:
        since = (ws_dir / ".mochi" / "base").stat().st_mtime
    except OSError:
        return False
    for dp, dns, fns in os.walk(ws_dir):
        dns[:] = [d for d in dns if d not in SKIP_DIRS]
        for f in fns:
            try:
                if os.stat(os.path.join(dp, f)).st_mtime > since + 1:
                    return True
            except OSError:
                pass
    return False


def stop(ev):
    if ev.get("stop_hook_active"):
        return None
    w = workspace(ev.get("cwd") or os.getcwd())
    if not w:
        return None
    root, name = w
    ws = root / "ws" / name
    if os.environ.get("MOCHI_COORDINATE") != "0" and watch_file(ws).exists():
        return notice(ws, action="stop")
    if not edited_since_landing(ws):
        return None
    try:
        r = subprocess.run(["mochi", "workspace", "status", name, "--json"], cwd=root / "ws" / name,
                           capture_output=True, text=True, timeout=25)
        st = json_report(r.stdout)
    except Exception:
        st = None
    if st and st.get("ok") and st.get("clean"):
        return None
    if st and st.get("ok"):
        n = len(st.get("changed", [])) + len(st.get("added", [])) + len(st.get("removed", []))
        what = f"has {n} file(s) not landed"
    else:  # status cannot say (e.g. a conflicted base): files changed since the last landing
        what = "has files changed since its last landing"
    return show(f"Workspace `{name}` {what}. If the work is done and tested, land it: "
                f"`mochi land --intent \"<what this change does>\" {name}`. If you are leaving it unlanded on purpose, say so and stop.")


# ---- main ----

def main():
    args = sys.argv[1:]
    mode = args[0] if args else ""
    plain = "--plain" in args
    try:
        ev = json.load(sys.stdin)
    except Exception:
        ev = {}
    try:
        out = {"session": session, "pre": pre, "post": post, "stop": stop}.get(mode, lambda e: None)(ev)
    except Exception:
        out = None
    if not out:
        return 0
    if mode == "pre":
        print(out, file=sys.stderr)
        return 2
    if plain:
        print(out)
    elif mode == "stop":
        print(json.dumps({"decision": "block", "reason": out}))
    else:
        event = {"session": "SessionStart", "post": "PostToolUse"}[mode]
        print(json.dumps({"hookSpecificOutput": {"hookEventName": event, "additionalContext": out}}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
