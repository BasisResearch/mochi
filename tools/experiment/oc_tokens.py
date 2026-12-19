#!/usr/bin/env python3
"""Tokens of one finished opencode run, into <run>/tokens.json (no model calls): read straight from each
role's session database, deduplicated per message id, with the categories of coord/tracker.py. Sessions are
all counted, whatever project opencode filed them under (arm A's workspaces are git repositories, arm C's not).

Usage: oc_tokens.py RUN_DIR"""
import ast, json, pathlib, re, sqlite3, sys

rd = pathlib.Path(sys.argv[1]).resolve()
def classifier():
    """tracker.py's own rules (MERGE_CMD, VCS_CMD, classify_cmds), taken from its source: it builds the
    dashboard when imported, and a second copy of the rules here could drift from the preregistered ones."""
    src = (pathlib.Path(__file__).resolve().parents[2] / "coord" / "tracker.py").read_text()
    want = {"MERGE_CMD", "VCS_CMD", "classify_cmds"}
    body = [n for n in ast.parse(src).body
            if getattr(n, "name", None) in want or isinstance(n, ast.Assign) and getattr(n.targets[0], "id", None) in want]
    ns = {"re": re}
    exec(compile(ast.Module(body, []), "tracker.py", "exec"), ns)
    return ns["classify_cmds"]


classify = classifier()
KEYS = ("input", "output", "cache_write", "cache_read")
out = {"run": rd.name, "roles": {}}
spawned = {json.loads(l)["agent"] for l in open(rd / "events.jsonl") if '"spawned"' in l}
for d in sorted(rd / ".opencode" / r for r in spawned):     # every agent that was started, or it is an error
    db = d / "opencode" / "opencode.db"
    if not db.exists():
        sys.exit(f"no session database for {d.name}: {db}")
    con = sqlite3.connect(db)
    cmds = {}
    for mid, data in con.execute("select message_id, data from part"):
        p = json.loads(data)
        if p.get("type") == "tool":
            cmds.setdefault(mid, []).append(((p.get("state") or {}).get("input") or {}).get("command", ""))
    tot, cats, n = dict.fromkeys(KEYS, 0), {}, 0
    for mid, data in con.execute("select id, data from message"):
        m = json.loads(data); t = m.get("tokens")
        if m.get("role") != "assistant" or not t:
            continue
        c = t.get("cache") or {}
        u = {"input": t.get("input") or 0, "output": (t.get("output") or 0) + (t.get("reasoning") or 0),
             "cache_write": c.get("write") or 0, "cache_read": c.get("read") or 0}
        n += 1
        cat = classify(cmds.get(mid, []), d.name)
        row = cats.setdefault(cat, {"messages": 0, "tokens": 0})
        row["messages"] += 1; row["tokens"] += sum(u.values())
        for k in KEYS:
            tot[k] += u[k]
    con.close()
    out["roles"][d.name] = {"messages": n, **tot, "total": sum(tot.values()), "categories": cats}
out["total"] = sum(r["total"] for r in out["roles"].values())
out["merge_turns"] = sum(r["categories"].get("merge", {}).get("messages", 0) for r in out["roles"].values())
json.dump(out, open(rd / "tokens.json", "w"), indent=1)
print(json.dumps({"run": out["run"], "total": out["total"], "merge_turns": out["merge_turns"],
                  **{k: v["total"] for k, v in out["roles"].items()}}))
