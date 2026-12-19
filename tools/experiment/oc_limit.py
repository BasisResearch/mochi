#!/usr/bin/env python3
"""PREREG's per-agent timeout for an opencode run: 45 minutes of wall-clock from the agent's `spawned` event.

  oc_limit.py RUN_DIR [--dry] [--limit SECS]    (root, on the box; safe to restart: it reads events.jsonl)

At the limit each agent's state is recorded in /root/e1-1869/limits/RUN.json, then its process is stopped.
A `timeout` event is logged when it was still in a turn; one that had ended its turn finished in time.
`progressing` (for the sensitivity analysis only) = still in a turn, and it completed a step in the last
10 minutes. The numbers behind it are kept, so another definition can be applied later."""
import json, os, pathlib, signal, sqlite3, subprocess, sys, time

OUT, RECENT = pathlib.Path("/root/e1-1869/limits"), 600


def tree(pid):
    """pid and all its descendants."""
    kids = {}
    for line in subprocess.run(["ps", "-eo", "pid=,ppid="], capture_output=True, text=True).stdout.splitlines():
        p, pp = map(int, line.split()); kids.setdefault(pp, []).append(p)
    out = [pid]
    for p in out:
        out += kids.get(p, [])
    return out


def stop(pid):
    ps = tree(pid)
    for sig, wait in ((signal.SIGTERM, 5), (signal.SIGKILL, 0)):
        for p in ps:
            try: os.kill(p, sig)
            except ProcessLookupError: pass
        time.sleep(wait)


def process(rd, role):
    for p in subprocess.run(["pgrep", "-u", "e1oc", "-f", "^opencode --auto"], capture_output=True, text=True).stdout.split():
        try: cwd = pathlib.Path(f"/proc/{p}/cwd").resolve()
        except OSError: continue
        if cwd.name == role and rd in cwd.parents:
            return int(p)


def state(rd, role, start, now):
    c = sqlite3.connect(f"file:{rd}/.opencode/{role}/opencode/opencode.db?mode=ro", uri=True, timeout=10)
    ms = [json.loads(d) for (d,) in c.execute("select data from message order by time_created, id")]
    c.close()
    a = [m for m in ms if m.get("role") == "assistant"]
    done = [m["time"]["completed"] / 1000 for m in a if (m.get("time") or {}).get("completed")]
    last = ms[-1] if ms else {}
    ended = last.get("role") == "assistant" and bool(last.get("error") or last.get("finish") not in (None, "tool-calls"))
    age = now - max(done) if done else None
    return {"in_turn": not ended, "steps": len(done), "steps_last_10min": sum(now - t <= RECENT for t in done),
            "last_step_age_s": age and round(age), "progressing": not ended and age is not None and age <= RECENT,
            "tokens": sum((m.get("tokens") or {}).get("total") or 0 for m in a),
            "total_s": round((max(done) if ended and done else now) - start), "error": str(last.get("error") or "")[:200]}


def main():
    rd = pathlib.Path(sys.argv[1]).resolve(); dry = "--dry" in sys.argv
    limit = float(sys.argv[sys.argv.index("--limit") + 1]) if "--limit" in sys.argv else 2700
    if not dry and limit != 2700:
        raise SystemExit("oc_limit: the preregistered limit is 2700 s; another one is only for --dry")
    evs = [json.loads(l) for l in open(rd / "events.jsonl")]
    start = {e["agent"]: e["ts"] / 1000 for e in evs if e["event"] == "spawned"}
    OUT.mkdir(exist_ok=True); f = OUT / (rd.name + ".json")
    rec = json.load(open(f)) if f.exists() and not dry else {}
    while set(start) - set(rec):
        for role in sorted(set(start) - set(rec), key=start.get):
            now = time.time(); pid = process(rd, role)
            if pid and now < start[role] + limit:
                continue
            r = dict(state(rd, role, start[role], now), limit_s=limit, reached_limit=bool(pid), spawned=start[role], at=now)
            r["timed_out"] = bool(pid) and r["in_turn"]
            rec[role] = r; print(role, json.dumps(r), flush=True)
            if not dry:
                if pid:
                    stop(pid)
                    if r["timed_out"]:
                        subprocess.run(["setpriv", "--reuid", "e1oc", "--regid", "e1oc", "--init-groups", "--no-new-privs",
                                        str(rd / "bin" / "event"), "timeout", f"agent={role}"], cwd="/")
                f.write_text(json.dumps(rec, indent=1) + "\n")
        time.sleep(2)


if __name__ == "__main__":
    main()
