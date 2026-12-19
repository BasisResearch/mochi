#!/usr/bin/env python3
"""Where each opencode agent of a run stands, from its session database (no model calls).

  oc_status.py RUN_DIR                one line per role: state, messages, tokens, last tool
  oc_status.py RUN_DIR --wait SECS    return at the first change worth acting on: an agent ended its turn
                                      or its process is gone, a new ticket in queue/, or SECS are over
State: working | ended (its last message finished without a tool call) | gone | none."""
import json, pathlib, sqlite3, subprocess, sys, time

def look(rd, role):
    db = rd / ".opencode" / role / "opencode" / "opencode.db"
    live = subprocess.run(["pgrep", "-u", "e1oc", "-f", f"^opencode --auto"], capture_output=True, text=True).stdout.split()
    alive = any(pathlib.Path(f"/proc/{p}/cwd").resolve().name == role for p in live if pathlib.Path(f"/proc/{p}").exists())
    if not db.exists():
        return {"state": "none" if alive else "gone"}
    c = sqlite3.connect(f"file:{db}?mode=ro", uri=True, timeout=10)
    ms = [(i, json.loads(d)) for i, d in c.execute("select id, data from message order by time_created, id")]
    ps = [json.loads(d) for (d,) in c.execute("select data from part order by time_created, id")]
    c.close()
    a = [m for _, m in ms if m.get("role") == "assistant"]
    tools = [p for p in ps if p.get("type") == "tool"]
    text = [p.get("text", "") for p in ps if p.get("type") == "text"]
    last = ms[-1][1] if ms else {}
    ended = last.get("role") == "assistant" and (last.get("error") or last.get("finish") not in (None, "tool-calls"))
    return {"state": "gone" if not alive else "ended" if ended else "working", "messages": len(a),
            "tokens": sum((m.get("tokens") or {}).get("total") or 0 for m in a), "error": str(last.get("error") or "")[:200],
            "tool": str(((tools[-1].get("state") or {}).get("input") or {}) if tools else "")[:100],
            "said": text[-1][-120:] if ended and text else ""}

if __name__ == "__main__":
    rd = pathlib.Path(sys.argv[1]).resolve()
    roles = [r for r in json.load(open(rd / "run.json"))["workspaces"] if r != "taskA"]
    snap = lambda: {r: look(rd, r) for r in roles}
    tickets = lambda: sorted(p.name for p in (rd / "queue").glob("t*.json"))
    first, t0 = snap(), tickets()
    if "--wait" in sys.argv:
        end = time.time() + float(sys.argv[sys.argv.index("--wait") + 1])
        key = lambda s: {r: (v["state"] in ("ended", "gone"), v.get("messages", 0) if v["state"] == "ended" else 0) for r, v in s.items()}
        while time.time() < end and key(snap()) == key(first) and tickets() == t0:
            time.sleep(5)
    for r, v in snap().items():
        print(r, json.dumps(v))
    print("tickets", tickets())
