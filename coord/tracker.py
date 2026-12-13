#!/usr/bin/env python3
"""Mochi fleet tracker (no model calls): git + Claude transcripts -> metrics.json.
Tokens: Claude message.usage, deduped per message id (max). Agents = transcript dir suffix (mochi-core -> core).
Headline: hours since the last accepted critical-path task, and output tokens spent since.

`tracker.py runs [--out FILE] [--projects DIR] [--opencode E1ROOT]`: E1 tokens grouped by run
(docs/experiment-plan.md). Per (run, role): input, output, cache-creation and cache-read tokens,
deduped per message id (max of each field), and the same split by turn category (implement / merge /
vcs), classified from the shell commands the message runs (rules in tools/experiment/PREREG.md).
Two sources:
- Claude termlings (the replication pilot): every termling of a run works in
  <...>/e1runs/<run>/<role> (arm C: <...>/e1runs/<run>/mochi/ws/<role>), so Claude's transcript folder
  is named ...-e1runs-<run>-<role>.
- opencode (the main grid, docs/c13-spec.md "Models and harness"): `bin/agent ROLE` gives each role
  its own data directory E1ROOT/<run>/.opencode/<role>; its sessions are read with `opencode export`.
  Per assistant message: input, output (+ reasoning), cache write and cache read."""
import json, glob, os, re, sys, subprocess, datetime as dt, pathlib
HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parent
now = dt.datetime.now().astimezone()

# --- E1: tokens by run ---------------------------------------------------------------
RUN_ID = r"e1-(?:\d{4}|pilot|dry)-[A-D]-W\d-k\d+-s\d\d-r\d+"
RUN_DIR = re.compile(r"e1runs-(" + RUN_ID + r")-(?:mochi-ws-)?(a\d+|resolver)$")
KINDS = ("input_tokens", "output_tokens", "cache_creation_input_tokens", "cache_read_input_tokens")
VCS_CMD = re.compile(r"\.\./bin/(land|handoff|conflicts)|\b(git|mochi|jj)\s+(status|log|diff|show|commit|add|snapshot|describe|fetch|branch|checkout|switch)\b")
MERGE_CMD = re.compile(r"\b(git|jj)\s+(rebase|merge|cherry-pick|mergetool)\b|\bresolve\b|\bmochi\s+conflicts\b|<<<<<<<|>>>>>>>")


def classify(msg, role):
    """A Claude message's turn category (see classify_cmds)."""
    cmds = [b.get("input", {}).get("command", "") for b in msg.get("content") or []
            if isinstance(b, dict) and b.get("type") == "tool_use"]
    return classify_cmds(cmds, role)


def classify_cmds(cmds, role):
    """Merge if the message runs a merge/rebase/conflict command or is the resolver's; else vcs if it
    runs a version-control command; else implement."""
    if role == "resolver":
        return "merge"
    text = "\n".join(c for c in cmds if isinstance(c, str))
    if MERGE_CMD.search(text):
        return "merge"
    if VCS_CMD.search(text):
        return "vcs"
    return "implement"


def runs_tokens(projects):
    best = {}
    # a session's subagents write their own transcripts under <project>/<session>/subagents/
    for f in glob.glob(os.path.join(projects, "*e1runs*", "**", "*.jsonl"), recursive=True):
        m = RUN_DIR.search(os.path.basename(os.path.relpath(f, projects).split(os.sep)[0]))
        if not m:
            continue
        run, role = m.groups()
        for line in open(f, errors="ignore"):
            try: r = json.loads(line)
            except Exception: continue
            msg = r.get("message") or {}
            u, mid = msg.get("usage"), msg.get("id")
            if not u or not mid:
                continue
            k = (run, role, mid)
            cur = best.setdefault(k, {"cat": "implement", **{x: 0 for x in KINDS}})
            for x in KINDS:
                cur[x] = max(cur[x], u.get(x) or 0)
            c = classify(msg, role)
            if c != "implement":          # a later chunk of the same message may carry its tool use
                cur["cat"] = c
    return summarise(best)


def oc_json(cmd, env):
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    t = r.stdout
    starts = [i for i in (t.find("{"), t.find("[")) if i >= 0]
    return json.loads(t[min(starts):]) if starts else None


def opencode_tokens(root, best=None):
    """Tokens from opencode's sessions: <root>/<run>/.opencode/<role>, one data directory per role."""
    best = {} if best is None else best
    for d in glob.glob(os.path.join(root, "*", ".opencode", "*")):
        run, role = pathlib.Path(d).parent.parent.name, pathlib.Path(d).name
        if not re.fullmatch(RUN_ID, run) or not re.fullmatch(r"a\d+|resolver", role):
            continue
        env = dict(os.environ, XDG_DATA_HOME=d)
        sessions = oc_json(["opencode", "session", "list", "--format", "json"], env) or []
        for s in sessions if isinstance(sessions, list) else sessions.get("sessions", []):
            ex = oc_json(["opencode", "export", s["id"]], env) or {}
            for m in ex.get("messages", []):
                info = m.get("info", m)
                tk = info.get("tokens")
                if info.get("role") != "assistant" or not tk:
                    continue
                cache = tk.get("cache") or {}
                u = {"input_tokens": tk.get("input") or 0,
                     "output_tokens": (tk.get("output") or 0) + (tk.get("reasoning") or 0),
                     "cache_creation_input_tokens": cache.get("write") or 0,
                     "cache_read_input_tokens": cache.get("read") or 0}
                cmds = [(p.get("state") or {}).get("input", {}).get("command", "") for p in m.get("parts", [])
                        if p.get("type") == "tool"]
                cur = best.setdefault((run, role, info.get("id")), {"cat": "implement", **{x: 0 for x in KINDS}})
                for x in KINDS:
                    cur[x] = max(cur[x], u[x])
                cur["cat"] = classify_cmds(cmds, role)
    return best


def summarise(best):
    out = {}
    for (run, role, _), v in best.items():
        rr = out.setdefault(run, {"roles": {}, "total": {x: 0 for x in KINDS}, "by_cat": {}})
        ro = rr["roles"].setdefault(role, {x: 0 for x in KINDS})
        cat = rr["by_cat"].setdefault(v["cat"], {"messages": 0, **{x: 0 for x in KINDS}})
        cat["messages"] += 1
        for x in KINDS:
            ro[x] += v[x]; rr["total"][x] += v[x]; cat[x] += v[x]
        rr["messages"] = rr.get("messages", 0) + 1
    for rr in out.values():
        rr["total"]["all"] = sum(rr["total"][x] for x in KINDS)
    return out


if len(sys.argv) > 1 and sys.argv[1] == "runs":
    args = sys.argv[2:]
    projects = args[args.index("--projects") + 1] if "--projects" in args else os.path.expanduser("~/.claude/projects")
    res = runs_tokens(projects)
    if "--opencode" in args:
        oc = summarise(opencode_tokens(args[args.index("--opencode") + 1]))
        for run, v in oc.items():
            res.setdefault(run, v)["harness"] = "opencode"
    dest = args[args.index("--out") + 1] if "--out" in args else None
    if dest:
        json.dump(res, open(dest, "w"), indent=1)
    else:
        print(json.dumps(res, indent=1))
    sys.exit(0)

# The board is one file per item (coord/tasks/<ID>.json); tools/board.py assembles it.
# No .pyc beside it: Mochi lands every file in a workspace, so a generated one
# would be landed by whoever renders next.
sys.dont_write_bytecode = True
sys.path.insert(0, str(REPO / "tools"))
import board as board_tool                                    # noqa: E402
tasks = board_tool.assemble(str(HERE / "tasks"))
acc = [dt.datetime.fromisoformat(t["accepted_at"]).astimezone() for t in tasks
       if t.get("crit") and t.get("accepted_at")]
last_acc = max(acc) if acc else None

def tokens(since):
    per, seen = {}, {}
    for f in glob.glob(os.path.expanduser("~/.claude/projects/-Users-kirancodes-Documents-code-mochi*/*.jsonl")):
        agent = os.path.basename(os.path.dirname(f)).replace("-Users-kirancodes-Documents-code-", "") or "mochi"
        if os.path.getmtime(f) < since.timestamp(): continue
        for line in open(f, errors="ignore"):
            try: r = json.loads(line)
            except Exception: continue
            m = r.get("message") or {}
            u, mid, ts = m.get("usage"), m.get("id"), r.get("timestamp")
            if not u or not mid or not ts: continue
            if dt.datetime.fromisoformat(ts.replace("Z", "+00:00")) < since: continue
            k = (agent, mid); o = u.get("output_tokens", 0)
            if o >= seen.get(k, -1): seen[k] = o
    for (a, _), o in seen.items():
        per.setdefault(a, 0); per[a] += o
    return per

def git_window(since):
    out = subprocess.run(["git", "-C", str(REPO), "log", "--all", f"--since={since.isoformat()}", "--numstat", "--format=@%H"],
                         capture_output=True, text=True).stdout
    commits = docs = lean = doclines = 0; files = []
    def flush():
        nonlocal docs
        if files and all(f.endswith((".md", ".txt")) for f, _ in files): docs += 1
    for line in out.splitlines():
        if line.startswith("@"):
            flush(); files = []; commits += 1
        elif line.strip():
            a, _, p = line.split("\t", 2)
            n = int(a) if a.isdigit() else 0
            files.append((p, n))
            if p.endswith(".lean"): lean += n
            if p.endswith(".md"): doclines += n
    flush()
    return {"commits": commits, "docs_only_commits": docs, "docs_only_share": round(docs / commits, 3) if commits else 0,
            "lean_lines_added": lean, "docs_lines_added": doclines}

def window(since):
    per = tokens(since)
    w = git_window(since)
    w["tokens"] = {"output": sum(per.values())}
    return {"from": since.isoformat(timespec="seconds"), "to": now.isoformat(timespec="seconds"), "fleet": w,
            "agents": {a: {"tokens": {"output": o}} for a, o in sorted(per.items())}}

m = {"generated_at": now.isoformat(timespec="seconds"), "board_present": True,
     "notes": "output tokens from Claude transcripts under ~/.claude/projects/*mochi*, deduped per message id; commits on all branches; docs-only = only .md/.txt changed.",
     "windows": {"today": window(now.replace(hour=0, minute=0, second=0, microsecond=0)),
                 "last24h": window(now - dt.timedelta(hours=24))}}
if last_acc:
    m["hours_since_last_accepted_crit"] = round((now - last_acc).total_seconds() / 3600, 1)
    m["tokens_since_last_accepted_crit"] = sum(tokens(last_acc).values())
json.dump(m, open(HERE / "metrics.json", "w"), indent=1)
print("metrics:", m.get("hours_since_last_accepted_crit"), "h since last accepted crit;", m.get("tokens_since_last_accepted_crit"), "output tokens since")
