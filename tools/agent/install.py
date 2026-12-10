#!/usr/bin/env python3
"""Install the Mochi agent skill and hooks for a coding harness (docs/agent-skill.md).

  tools/agent/install.py claude|codex|opencode|all [--home DIR] [--uninstall] [--dry-run]

Idempotent: a second run changes nothing. It touches only these files, under
HOME (default $HOME; opencode's config is $XDG_CONFIG_HOME/opencode if set):

  all       .local/share/mochi/agent/mochi_hook.py, .local/share/mochi/agent/skill/mochi/SKILL.md
  claude    .claude/skills/mochi/SKILL.md; .claude/settings.json (only hook entries running mochi_hook.py)
  codex     .codex/skills/mochi/SKILL.md; .codex/config.toml (only the block between the mochi markers)
  opencode  .config/opencode/skills/mochi/SKILL.md, .config/opencode/plugins/mochi.js

Codex runs new hooks only after a person approves them in its hooks review
screen (`codex`, then the review prompt). This script never writes Codex's
trusted hashes (`[hooks.state]`): that approval is the user's.
"""
import json, os, pathlib, sys, tomllib

SRC = pathlib.Path(__file__).resolve().parent
MARK_BEGIN = "# >>> mochi agent hooks (tools/agent/install.py; Codex runs them once you approve them in its hooks review) >>>"
MARK_END = "# <<< mochi agent hooks <<<"


class Plan:
    def __init__(self, dry):
        self.dry, self.changed = dry, []

    def write(self, path, text):
        path = pathlib.Path(path)
        if path.is_file() and path.read_text() == text:
            return
        self.changed.append(f"write {path}")
        if not self.dry:
            path.parent.mkdir(parents=True, exist_ok=True)
            tmp = path.with_name(path.name + ".mochi-tmp")
            tmp.write_text(text)
            if path.exists():
                os.chmod(tmp, path.stat().st_mode & 0o7777)
            os.replace(tmp, path)

    def remove(self, path):
        path = pathlib.Path(path)
        if not path.exists():
            return
        self.changed.append(f"remove {path}")
        if not self.dry:
            path.unlink()
            for d in (path.parent, path.parent.parent):  # an emptied skills/mochi dir
                try:
                    if d.name in ("mochi", "skill") and not any(d.iterdir()):
                        d.rmdir()
                except OSError:
                    pass


def paths(home):
    cfg = pathlib.Path(os.environ["XDG_CONFIG_HOME"]) if os.environ.get("XDG_CONFIG_HOME") and home == pathlib.Path.home() else home / ".config"
    data = home / ".local/share/mochi/agent"
    return {
        "data": data, "hook": data / "mochi_hook.py", "data_skill": data / "skill/mochi/SKILL.md",
        "claude_skill": home / ".claude/skills/mochi/SKILL.md", "claude_settings": home / ".claude/settings.json",
        "codex_skill": home / ".codex/skills/mochi/SKILL.md", "codex_config": home / ".codex/config.toml",
        "opencode_skill": cfg / "opencode/skills/mochi/SKILL.md", "opencode_plugin": cfg / "opencode/plugins/mochi.js",
    }


def hook_cmd(p, mode):
    return f"python3 '{p['hook']}' {mode}"


EVENTS = [("SessionStart", None, "session", 10), ("PreToolUse", "Bash", "pre", 10),
          ("PostToolUse", "Bash", "post", 40), ("Stop", None, "stop", 40)]


def ours(entry):
    return all("mochi_hook.py" in h.get("command", "") for h in entry.get("hooks", [])) and entry.get("hooks")


def claude(plan, p, uninstall):
    s = p["claude_settings"]
    text = s.read_text() if s.is_file() else ""
    try:
        cfg = json.loads(text) if text.strip() else {}
    except json.JSONDecodeError as e:
        sys.exit(f"error: {s} is not valid JSON ({e}); not touching it")
    hooks = cfg.get("hooks", {})
    for ev, matcher, mode, timeout in EVENTS:
        kept = [e for e in hooks.get(ev, []) if not ours(e)]
        if not uninstall:
            e = {"matcher": matcher} if matcher else {}
            e["hooks"] = [{"type": "command", "command": hook_cmd(p, mode), "timeout": timeout}]
            kept.append(e)
        if kept:
            hooks[ev] = kept
        else:
            hooks.pop(ev, None)
    if hooks:
        cfg["hooks"] = hooks
    else:
        cfg.pop("hooks", None)
    new = json.dumps(cfg, indent=2) + "\n"
    if text and json.loads(text) == cfg:
        return  # same content: leave the file's formatting alone
    if uninstall and not text:
        return
    plan.write(s, new)


def codex_block(p):
    out = [MARK_BEGIN]
    for ev, _matcher, mode, timeout in EVENTS:
        out += [f"[[hooks.{ev}]]", "", f"[[hooks.{ev}.hooks]]", 'type = "command"',
                f"command = {json.dumps(hook_cmd(p, mode))}", f"timeout = {timeout}", ""]
    return "\n".join(out[:-1] + [MARK_END]) + "\n"


def codex(plan, p, uninstall):
    c = p["codex_config"]
    text = c.read_text() if c.is_file() else ""
    if text.count(MARK_BEGIN) > 1 or text.count(MARK_BEGIN) != text.count(MARK_END):
        sys.exit(f"error: {c} has a damaged mochi block; fix it by hand")
    if MARK_BEGIN in text:
        a = text.index(MARK_BEGIN)
        b = text.index(MARK_END) + len(MARK_END)
        b += 1 if text[b:b + 1] == "\n" else 0
        head, tail = text[:a], text[b:]
    else:
        head, tail = text, ""
    if uninstall:
        new = head.rstrip("\n") + ("\n" if head.strip() else "") + tail
        if new.strip() == "" and not text.strip():
            return
    elif MARK_BEGIN in text:
        new = head + codex_block(p) + tail  # in place: other hooks keep their positions
    else:
        # a new block goes last, so the Codex trust keys of hooks already there keep their indexes
        rest = text.rstrip("\n")
        new = (rest + "\n\n" if rest else "") + codex_block(p)
    try:
        tomllib.loads(new)
    except tomllib.TOMLDecodeError as e:
        sys.exit(f"error: {c} would not be valid TOML ({e}); not touching it")
    if new != text:
        plan.write(c, new)


def install(target, home, uninstall, dry):
    p = paths(home)
    plan = Plan(dry)
    skill = (SRC / "skill/mochi/SKILL.md").read_text()
    targets = ["claude", "codex", "opencode"] if target == "all" else [target]
    for t in targets:
        if uninstall:
            plan.remove(p[f"{t}_skill"])
        else:
            plan.write(p[f"{t}_skill"], skill)
        if t == "claude":
            claude(plan, p, uninstall)
        elif t == "codex":
            codex(plan, p, uninstall)
        elif t == "opencode":
            if uninstall:
                plan.remove(p["opencode_plugin"])
            else:
                js = (SRC / "opencode/mochi.js").read_text().replace("@HOOK@", str(p["hook"]))
                plan.write(p["opencode_plugin"], js)
    # the shared hook: kept while any harness uses it
    def used(t):
        if t in targets and uninstall:
            return False
        return p[f"{t}_skill"].exists() or (t in targets and not uninstall)
    if any(used(t) for t in ("claude", "codex", "opencode")):
        plan.write(p["hook"], (SRC / "mochi_hook.py").read_text())
        plan.write(p["data_skill"], skill)
    else:
        plan.remove(p["hook"])
        plan.remove(p["data_skill"])
    for line in plan.changed:
        print(("would " if dry else "") + line)
    if not plan.changed:
        print("nothing to do")
    if "codex" in targets and not uninstall and any("config.toml" in l for l in plan.changed):
        print("codex: run `codex` once and approve the mochi hooks in its hooks review; they do not run before that")


def main(argv):
    args = list(argv)
    home, uninstall, dry = pathlib.Path.home(), False, False
    if "--home" in args:
        i = args.index("--home")
        home = pathlib.Path(args[i + 1]).expanduser().resolve()
        del args[i:i + 2]
    if "--uninstall" in args:
        uninstall = True; args.remove("--uninstall")
    if "--dry-run" in args:
        dry = True; args.remove("--dry-run")
    if len(args) != 1 or args[0] not in ("claude", "codex", "opencode", "all"):
        print(__doc__.strip().splitlines()[2].strip(), file=sys.stderr)
        return 2
    install(args[0], home, uninstall, dry)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
