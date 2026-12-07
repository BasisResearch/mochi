#!/usr/bin/env python3
"""Mochi fleet tracker (no model calls): git + Claude transcripts -> metrics.json.
Tokens: Claude message.usage, deduped per message id (max). Agents = transcript dir suffix (mochi-core -> core).
Headline: hours since the last accepted critical-path task, and output tokens spent since.

`tracker.py runs [--out FILE] [--projects DIR]`: E1 tokens grouped by run (docs/experiment-plan.md).
Every termling of a run works in <...>/e1runs/<run>/<role>, so Claude's transcript folder is named
...-e1runs-<run>-<role>. Per (run, role): input, output, cache-creation and cache-read tokens, deduped
per message id (max of each field), and the same split by turn category (implement / merge / vcs),
classified from the Bash commands the message runs (rules in tools/experiment/PREREG.md)."""
import json, glob, os, re, sys, subprocess, datetime as dt, pathlib
HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parent
now = dt.datetime.now().astimezone()

# --- E1: tokens by run ---------------------------------------------------------------
RUN_DIR = re.compile(r"e1runs-(e1-(?:\d{4}|pilot)-[A-D]-W\d-k\d+-s\d\d-r\d)-(a\d+|resolver)$")
KINDS = ("input_tokens", "output_tokens", "cache_creation_input_tokens", "cache_read_input_tokens")
VCS_CMD = re.compile(r"\.\./bin/(land|handoff)|\b(git|mochi|jj)\s+(status|log|diff|show|commit|add|snapshot|describe|fetch|branch|checkout|switch)\b")
MERGE_CMD = re.compile(r"\b(git|jj)\s+(rebase|merge|cherry-pick|mergetool)\b|\bresolve\b|\bmochi\s+conflicts\b|<<<<<<<|>>>>>>>")


def classify(msg, role):
    """A message's turn category: merge if it runs a merge/rebase/conflict command or is the resolver's;
    else vcs if it runs a version-control command; else implement."""
    if role == "resolver":
        return "merge"
    cmds = [b.get("input", {}).get("command", "") for b in msg.get("content") or []
            if isinstance(b, dict) and b.get("type") == "tool_use"]
    text = "\n".join(cmds)
    if MERGE_CMD.search(text):
        return "merge"
    if VCS_CMD.search(text):
        return "vcs"
    return "implement"


def runs_tokens(projects):
    best = {}
    for f in glob.glob(os.path.join(projects, "*e1runs*", "*.jsonl")):
        m = RUN_DIR.search(os.path.basename(os.path.dirname(f)))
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
    dest = args[args.index("--out") + 1] if "--out" in args else None
    if dest:
        json.dump(res, open(dest, "w"), indent=1)
    else:
        print(json.dumps(res, indent=1))
    sys.exit(0)

tasks = json.load(open(HERE / "tasks.json"))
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
