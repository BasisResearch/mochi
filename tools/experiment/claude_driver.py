#!/usr/bin/env python3
"""The lead's helper for the claude harness (claude_driver.md). Reads a run prepared with
`prepare_run.py --harness claude`; never starts or talks to an agent itself (the lead does that in
Cove), and makes no model calls.

  claude_driver.py spawns RUN_DIR [--host H] [--cove-remote PATH]
                                               the Cove spawns, resolver first, as JSON: name, command,
                                               kill, and the frame size. command runs on the lead's own
                                               Mac: `cove-remote attach --session <run>-<role> --cwd <ws>
                                               H -- su - evals -c '<run.json launch>'` (cove-remote
                                               reaches the box as root; the agents run as evals). kill
                                               ends the box session: closing the termling only detaches
  claude_driver.py status RUN_DIR              per role: spawned, last turn (said DONE/IDLE, when),
                                               done marker, landed, git attempts; open tickets; and
                                               what the lead should do now ("todo")
  claude_driver.py wait RUN_DIR [--timeout S]  block until something the lead acts on happens (a turn
                                               ends, a done marker, a new ticket, a land) or S
                                               seconds pass (default 600), then print status
  claude_driver.py finish RUN_DIR              touch <run>/finished (stops the capture and arm B's
                                               queue) and log `finished`

Completion: an agent is done when it has run `../bin/done` (<run>/done/<ws>, event agent_done) or
its last turn said DONE (Stop hook: event turn_end said=DONE), and it has landed: a `land` with no
conflicts, or (arm C) a resolve of its conflicted landing (grade_run.landings). A done agent that
has not landed is reported, not nudged: the lead sends agents nothing mid-run but the resolver's
"New ticket in ../queue/." (PREREG); its feature counts as not landed.
"""
import json, math, os, pathlib, shlex, subprocess, sys, time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import grade_run  # noqa: E402

TIMEOUT_S = 45 * 60          # PREREG: per-agent timeout
DEFAULT_HOST = "hetzner-mochi"


def meta(rd):
    return json.load(open(rd / "run.json"))


def roles(m):
    return ["resolver"] + [r for r in m["workspaces"] if r not in ("resolver", "taskA")]


COVE_REMOTE = "/Users/kirancodes/Documents/code/kitty/cove/bin/cove-remote"


def spawns(rd, host, cove_remote=COVE_REMOTE):
    m = meta(rd)
    rs = roles(m)
    k = len(rs) - 1
    cols = min(4, k + 1)
    rows = math.ceil((k + 1) / cols)
    return {"frame": {"title": m["run"], "w": 40 + 660 * cols, "h": 80 + 500 * rows},
            "spawns": [{"role": r, "name": f"{m['run']} {r}", "session": f"{m['run']}-{r}",
                        "command": f"{cove_remote} attach --session {m['run']}-{r} --cwd {shlex.quote(m['workspaces'][r])} "
                                   f"{host} -- {as_owner(m, m['launch'][r])}",
                        "kill": f"ssh {host} /usr/local/bin/cove-remote local-kill {m['run']}-{r}",
                        "auto_mode": False} for r in rs]}


def as_owner(m, cmd):
    return f"su - {m['owner']} -c {shlex.quote(cmd)}" if m.get("owner") else cmd


def tickets(rd):
    return sorted(p.name for p in (rd / "queue").glob("*.json"))


def status(rd):
    m = meta(rd)
    evs = grade_run.events(rd)
    now = time.time()
    out = {"run": m["run"], "arm": m["arm"], "status": m["status"], "roles": {}, "tickets": tickets(rd),
           "finished": (rd / "finished").exists(), "todo": []}
    for r in roles(m):
        mine = [e for e in evs if grade_run.ws_of(e) == r or e.get("agent") == r]
        sp = [e for e in mine if e["event"] == "spawned"]
        turns = [e for e in mine if e["event"] == "turn_end"]
        lands = grade_run.landings(mine, evs, m["arm"]) if r != "resolver" else []
        last = max([e["ts"] for e in mine if e["event"] in ("spawned", "turn_end", "land", "agent_done")] or [0]) / 1000
        st = {"spawned": bool(sp), "session": sp[-1].get("session") if sp else None,
              "turns": len(turns), "said": turns[-1].get("said") if turns else None,
              "last_tail": turns[-1].get("tail") if turns else None,
              "idle_s": round(now - last) if last else None,
              "done_marker": (rd / "done" / r).exists(),
              "landed": bool(lands),
              "conflicted_lands": sum(e["event"] == "land" and bool(e.get("conflicts")) for e in mine),
              "git_attempts": sum(e["event"] == "git_attempt" for e in mine),
              "lead_done": any(e["event"] in ("done", "timeout", "killed") for e in mine)}
        st["done"] = (st["done_marker"] or st["said"] == "DONE") and r != "resolver"
        out["roles"][r] = st
        if r == "resolver" or st["lead_done"]:
            continue
        if not st["spawned"]:
            out["todo"].append(f"spawn {r}")
        elif st["done"] and st["landed"]:
            out["todo"].append(f"{r} is done and landed: ./bin/event done agent={r}, then kill it (termling and box session)")
        elif st["done"]:
            out["todo"].append(f"{r} says done but has not landed: ./bin/event done agent={r} landed=no, then kill it")
        elif st["idle_s"] is not None and st["idle_s"] > TIMEOUT_S:
            out["todo"].append(f"{r} silent for {st['idle_s'] // 60} min: ./bin/event timeout agent={r}, then kill it")
    told = [e for e in evs if e["event"] == "resolver_told"]
    if out["tickets"] and (not told or told[-1].get("tickets") != ",".join(out["tickets"])):
        out["todo"].append("send the resolver \"New ticket in ../queue/.\", then "
                           f"./bin/event resolver_told tickets={','.join(out['tickets'])}")
    agents = [v for r, v in out["roles"].items() if r != "resolver"]
    if agents and all(v["lead_done"] for v in agents) and not out["tickets"] and not out["finished"]:
        out["todo"].append("every agent is done and no ticket is open: kill the resolver, then claude_driver.py finish")
    return out


def fingerprint(rd):
    evs = grade_run.events(rd)
    keys = [e["ts"] for e in evs if e["event"] in ("turn_end", "agent_done", "land", "resolve", "handoff", "spawned")]
    return (len(keys), max(keys or [0]), tuple(tickets(rd)), tuple(sorted(p.name for p in (rd / "done").glob("*"))))


def wait(rd, timeout):
    start, fp = time.time(), fingerprint(rd)
    while time.time() - start < timeout:
        time.sleep(5)
        if fingerprint(rd) != fp:
            break
    return status(rd)


def finish(rd):
    (rd / "finished").touch()
    subprocess.run([str(rd / "bin" / "event"), "finished", "ws="], check=True)
    return status(rd)


if __name__ == "__main__":
    a = sys.argv[1:]
    if len(a) < 2:
        sys.exit(__doc__)
    cmd, rd = a[0], pathlib.Path(a[1]).resolve()
    opt = lambda k, d: a[a.index(k) + 1] if k in a else d
    if cmd == "spawns":
        res = spawns(rd, opt("--host", DEFAULT_HOST), opt("--cove-remote", COVE_REMOTE))
    elif cmd == "status":
        res = status(rd)
    elif cmd == "wait":
        res = wait(rd, float(opt("--timeout", 600)))
    elif cmd == "finish":
        res = finish(rd)
    else:
        sys.exit(__doc__)
    print(json.dumps(res, indent=1))
