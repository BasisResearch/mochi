#!/usr/bin/env python3
"""A run's tools, installed as <run>/bin/{land,handoff,mq,event}. Every call
appends to <run>/events.jsonl, which grade_run.py reads.

  land [--status]   land the current workspace's change on main (per arm, from run.json)
  handoff WHAT      write a ticket for the resolver
  mq                arm B's merge queue: run it in the background for the whole run
  event NAME [k=v]  the lead's own events (spawned, done, killed, finished)

Events: land_clean (landed, no conflict reported), land_conflict, land_refused,
handoff, mq_enqueued, mq_merged, mq_failed, flags (arm C stale flags), and the
lead's events.
"""
import json, os, pathlib, subprocess, sys, time


def run_dir():
    p = pathlib.Path.cwd().resolve()
    for d in [p] + list(p.parents):
        if (d / "run.json").exists():
            return d
    raise SystemExit("not inside a run directory")


RD = None


def log(ev, **kw):
    with open(RD / "events.jsonl", "a") as f:
        f.write(json.dumps(dict(t=time.time(), ev=ev, ws=pathlib.Path.cwd().name, **kw)) + "\n")


def git(*a, check=True):
    r = subprocess.run(["git", *a], capture_output=True, text=True)
    if check and r.returncode:
        raise subprocess.CalledProcessError(r.returncode, a, r.stdout, r.stderr)
    return r


def ff_main(new, old):
    """Compare-and-swap main from old to new (new must contain old)."""
    if git("merge-base", "--is-ancestor", old, new, check=False).returncode:
        return False
    return git("update-ref", "refs/heads/main", new, old, check=False).returncode == 0


# --- arm A: rebase and fast-forward ----------------------------------------------

def land_git():
    if git("status", "--porcelain").stdout.strip():
        log("land_refused", why="uncommitted changes")
        sys.exit("land: commit your changes first")
    for _ in range(5):
        old = git("rev-parse", "main").stdout.strip()
        r = git("rebase", "main", check=False)
        if r.returncode:
            git("rebase", "--abort", check=False)
            log("land_conflict", main=old, out=(r.stdout + r.stderr)[-2000:])
            sys.exit("land: rebasing onto main conflicts (your branch is unchanged).\n" + (r.stdout + r.stderr)[-2000:])
        head = git("rev-parse", "HEAD").stdout.strip()
        if ff_main(head, old):
            log("land_clean", commit=head, main_before=old)
            print(f"land: main is now {head[:12]}")
            return
    log("land_refused", why="main kept moving")
    sys.exit("land: main kept moving; try again")


# --- arm B: merge queue ------------------------------------------------------------

def queue_file():
    return RD / "mq.jsonl"


def land_mq(status):
    ws = pathlib.Path.cwd().name
    if status:
        evs = [json.loads(l) for l in open(RD / "events.jsonl")]
        mine = [e for e in evs if e.get("item_ws") == ws or (e.get("ws") == ws and e["ev"].startswith("mq_"))]
        print(json.dumps(mine[-1] if mine else {"ev": "none"}))
        return
    if git("status", "--porcelain").stdout.strip():
        log("land_refused", why="uncommitted changes")
        sys.exit("land: commit your changes first")
    head = git("rev-parse", "HEAD").stdout.strip()
    with open(queue_file(), "a") as f:
        f.write(json.dumps({"ws": ws, "branch": git("branch", "--show-current").stdout.strip(), "commit": head}) + "\n")
    log("mq_enqueued", commit=head)
    print("land: queued; `../bin/land --status` shows progress")


def mq():
    """Process queue items in order: rebase onto main in a scratch worktree, test, fast-forward."""
    meta = json.load(open(RD / "run.json"))
    scratch = RD / ".mq"
    if not scratch.exists():
        subprocess.run(["git", "-C", str(RD / "repo.git"), "worktree", "add", "-q", "--detach", str(scratch), "main"],
                       check=True)
    done = 0
    while not (RD / "finished").exists():
        items = [json.loads(l) for l in open(queue_file())] if queue_file().exists() else []
        for it in items[done:]:
            os.chdir(scratch)
            old = git("rev-parse", "main").stdout.strip()
            git("checkout", "-q", "--detach", it["commit"])
            r = git("rebase", old, check=False)
            if r.returncode:
                git("rebase", "--abort", check=False)
                log("mq_failed", item_ws=it["ws"], why="conflict", out=(r.stdout + r.stderr)[-2000:])
                ticket(it["ws"], "merge queue: rebase onto main conflicts")
            else:
                ok, out = run_tests(meta, scratch)
                head = git("rev-parse", "HEAD").stdout.strip()
                if ok and ff_main(head, old):
                    log("mq_merged", item_ws=it["ws"], commit=head, main_before=old)
                    log("land_clean", item_ws=it["ws"], commit=head, main_before=old)
                else:
                    log("mq_failed", item_ws=it["ws"], why="tests" if not ok else "main moved", out=out[-2000:])
                    ticket(it["ws"], "merge queue: tests failed after rebase" if not ok else "merge queue: main moved")
            done += 1
        time.sleep(2)


def run_tests(meta, tree):
    """The queue's test command: the run's grader restricted to what is cheap per merge."""
    import grade_run
    return grade_run.quick_tests(meta, pathlib.Path(tree))


# --- arm C: Mochi (board task C13) ---------------------------------------------------

def land_mochi():
    r = subprocess.run(["mochi", "land", "--json"], capture_output=True, text=True)
    try:
        res = json.loads(r.stdout)
    except Exception:
        log("land_refused", why="mochi land failed", out=(r.stdout + r.stderr)[-2000:])
        sys.exit(r.stdout + r.stderr)
    if res.get("flags"):
        log("flags", flags=res["flags"])
    log("land_conflict" if res.get("conflicts") else "land_clean", commit=res.get("change"), mochi=res)
    print(r.stdout)


# --- arm D: jj -------------------------------------------------------------------

def land_jj():
    r = subprocess.run(["jj", "rebase", "-d", "main", "-r", "@-"], capture_output=True, text=True)
    st = subprocess.run(["jj", "log", "-r", "@-", "--no-graph", "-T", "if(conflict, 'conflict', 'ok') ++ ' ' ++ commit_id"],
                        capture_output=True, text=True).stdout.split()
    if r.returncode or not st:
        log("land_refused", why="jj rebase failed", out=(r.stdout + r.stderr)[-2000:])
        sys.exit(r.stdout + r.stderr)
    subprocess.run(["jj", "bookmark", "set", "main", "-r", "@-", "--allow-backwards"], check=True)
    subprocess.run(["jj", "git", "export"], check=True)
    log("land_conflict" if st[0] == "conflict" else "land_clean", commit=st[1])
    print("land: main is now", st[1][:12], "(with a recorded conflict)" if st[0] == "conflict" else "")


# --- shared ------------------------------------------------------------------------

def ticket(ws, what):
    q = RD / "queue"
    n = len(list(q.glob("*.json"))) + len(list((q / "done").glob("*.json")))
    p = q / f"t{n:03d}-{ws}.json"
    p.write_text(json.dumps({"workspace": ws, "what": what, "t": time.time()}))
    log("handoff", item_ws=ws, ticket=p.name, what=what)
    return p


def main():
    global RD
    RD = run_dir()
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    cmd, args = sys.argv[1], sys.argv[2:]
    arm = json.load(open(RD / "run.json"))["arm"]
    if cmd == "land":
        {"A": land_git, "B": lambda: land_mq("--status" in args), "C": land_mochi, "D": land_jj}[arm]()
    elif cmd == "handoff":
        print("handoff:", ticket(pathlib.Path.cwd().name, " ".join(args) or "conflict").name)
    elif cmd == "mq":
        mq()
    elif cmd == "event":
        log(args[0], **dict(a.split("=", 1) for a in args[1:]))
    else:
        sys.exit(f"unknown tool {cmd}")


if __name__ == "__main__":
    main()
