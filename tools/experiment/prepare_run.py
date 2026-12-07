#!/usr/bin/env python3
"""Materialise one run of the schedule: its repository, one workspace per agent
and one for the resolver, the prompts, and the run's tools.

  <root>/<run>/run.json          what the run is (arm, agents, taskset, rep, status, workload, base,
                                 tests, harness, each role's workspace); the site reads it
  <root>/<run>/repo.git          arms A, B, D: the run's repository; `main` starts at the base
  <root>/<run>/a1 .. a<k>        arms A, B, D: the agents' workspaces (each agent's cwd)
  <root>/<run>/resolver          arms A, B, D: the resolver's workspace
  <root>/<run>/mochi             arm C: the Mochi repository (no .git anywhere); the workspaces are
                                 mochi/ws/a1 .. a<k>, mochi/ws/resolver, with ws/bin and ws/queue
                                 linked to the run's, so `../bin/land` works from every workspace
  <root>/<run>/nogit/git         arm C: a `git` that refuses and logs a git_attempt event; first on
                                 the agents' PATH
  <root>/<run>/taskA             W2 only: the scripted breaking changes, committed, for the lead to land
  <root>/<run>/prompts/*.md      each termling's first message
  <root>/<run>/bin/land          land the workspace's change on main (per arm; logs events)
  <root>/<run>/bin/handoff       give a conflict to the resolver (same in every arm)
  <root>/<run>/bin/agent ROLE    start ROLE's agent in its workspace (opencode on the local model)
  <root>/<run>/bin/capture       arm C: the fanotify read capture for the run (docs/linux.md)
  <root>/<run>/queue/            the resolver's tickets
  <root>/<run>/events.jsonl      everything that happened, with times

Arms: A git worktrees, agents rebase; B git with a merge queue (bin/mq) that
rebases, tests and fast-forwards; C Mochi workspaces (`mochi land`, `mochi
conflicts`, `mochi resolve`; no git: only the grader runs `mogi export`); D jj
workspaces. Only the version-control paragraph of the prompts and the arm's
tools differ between arms.

Harness (docs/c13-spec.md, "Models and harness"): `opencode` (the main grid) runs
each agent with opencode against the local llama-server, its sessions kept per
role under <run>/.opencode/<role> for the token count; `claude` (the replication
pilot) is the Claude-termling procedure in LEAD.md.

Usage: prepare_run.py RUN_ID [--root DIR] [--source DIR] [--harness opencode|claude]
  --root    default /root/e1runs where /root is writable (the box; the site reads it), else
            tools/experiment/e1runs
  --source  use this local git repo instead of cloning the task's upstream
            (tests and the harness's self-test)
Arm C needs `mochi` (or $MOCHI) and, on Linux, `mochi-reads` (or $MOCHI_READS).
"""
import argparse, json, os, re, shutil, subprocess, sys, pathlib, time

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE / "data"
DJANGO = "https://github.com/django/django"


def sh(*cmd, cwd=None, check=True):
    return subprocess.run(cmd, cwd=cwd, check=check, capture_output=True, text=True).stdout.strip()


def find_run(run_id):
    sched = json.load(open(HERE / "schedule.json"))
    for r in sched["pilot"] + sched["runs"]:
        if r["run"] == run_id:
            return r
    raise SystemExit(f"prepare_run: no run {run_id} in schedule.json")


def find_set(set_id):
    ts = json.load(open(HERE / "tasksets.json"))
    for byk in ts["workloads"].values():
        for sets in byk.values():
            for s in sets:
                if s["id"] == set_id:
                    return s
    raise SystemExit(f"prepare_run: no task set {set_id}")


def cooperbench_task(s):
    d = DATA / "cooperbench" / "dataset" / s["repo"] / f"task{s['task_id']}"
    setup = (d / "setup.sh").read_text()
    url = re.search(r"git clone (\S+)", setup).group(1)
    base = re.search(r'BASE_COMMIT="([0-9a-f]+)"', setup).group(1)
    return d, url, base


def stale_rows():
    return {json.loads(l)["id"]: json.loads(l) for l in open(DATA / "stale-bench" / "results" / "realstale_batch.jsonl")}


def cached_clone(root, url):
    cache = root / ".cache" / re.sub(r"\W+", "_", url)
    if not cache.exists():
        cache.parent.mkdir(parents=True, exist_ok=True)
        sh("git", "clone", "-q", "--bare", "--filter=blob:none", url, str(cache))
    return cache


# --- tasks -------------------------------------------------------------------

def w1_tasks(s):
    d, _, _ = cooperbench_task(s)
    return [{"agent": f"a{i + 1}", "feature": f,
             "text": (d / f"feature{f}" / "feature.md").read_text()} for i, f in enumerate(s["features"])]


def w2_tasks(s):
    rows = stale_rows()
    out = []
    for i, iid in enumerate(s["instances"]):
        r = rows[iid]
        out.append({"agent": f"a{i + 1}", "instance": iid, "symbol": r["symbol"], "mechanism": r["mechanism"],
                    "oracle": r["oracle_test"], "text": r["task_B"] +
                    f"\n\nPut the new function in `{module_of(r['symbol'])}`, next to the helper it reuses."})
    return out


def w3_tasks(s):
    rows = stale_rows()
    by_sym = {}
    for r in rows.values():
        by_sym.setdefault(r["symbol"], r)
    out = []
    for i, sym in enumerate(s["helpers"]):
        r = by_sym[sym]
        mod = "django/utils/e1_" + sym.split(".")[-1] + ".py"
        out.append({"agent": f"a{i + 1}", "symbol": sym, "module": mod, "oracle": r["oracle_test"],
                    "text": r["task_B"] + f"\n\nPut the new function in a new module `{mod}` (create it), importing "
                    f"the helper it reuses from `{module_of(sym)}`. Do not edit any other file."})
    return out


def module_of(symbol):
    return "/".join(symbol.split(".")[:-1]) + ".py"


# --- prompts -----------------------------------------------------------------

VCS = {
    "A": "Version control: this directory is a git worktree on its own branch, started from `main`. Commit your "
         "work, then run `../bin/land`: it rebases your branch onto the current `main` and fast-forwards `main`. "
         "If the rebase conflicts, `../bin/land` says so and leaves your branch as it was; resolve it yourself "
         "(rebase onto `main` and run `../bin/land` again) or run `../bin/handoff \"<what conflicts>\"` to give it "
         "to the resolver, whose job that is.",
    "B": "Version control: this directory is a git worktree on its own branch, started from `main`. Commit your "
         "work, then run `../bin/land`: it puts your branch in the merge queue, which rebases it onto `main`, "
         "runs the tests and fast-forwards `main`. `../bin/land --status` shows where it is. If the queue rejects "
         "it, the queue gives it to the resolver, whose job that is; you may also fix it yourself and land again.",
    "C": "Version control: this directory is a Mochi workspace started from `main`; it is not a git repository and "
         "git is not available. When your work is ready, run `../bin/land`: it records the workspace as a change "
         "and lands it on `main` (`mochi land`), which never blocks, and moves this workspace onto the new `main`. "
         "It reports conflicts and stale flags (a file you read changed on `main` since you started). "
         "`../bin/conflicts` lists what is open (conflicted files F<n>, flagged landings L<n>). To resolve, run "
         "`../bin/fresh <name>` for a new workspace `../<name>` on the current `main` (a conflicted file is written as "
         "one side; every side is in `.mochi/conflicts/`), fix the files there, run the tests, and run "
         "`../bin/resolve <id>...` from it. Resolve them yourself or run `../bin/handoff \"<what>\"` to give them to "
         "the resolver.",
    "D": "Version control: this directory is a jj workspace started from `main` (see `jj help`). Describe your "
         "change, then run `../bin/land`: it rebases your change onto `main` and moves `main` to it; jj records any "
         "conflict in the commit instead of stopping. Resolve conflicts yourself or run `../bin/handoff \"<what>\"` "
         "to give them to the resolver.",
}


def agent_prompt(run, task, k):
    return (f"You are one of {k} developers working on this repository at the same time; the others are "
            f"implementing other changes. Your task:\n\n{task['text'].strip()}\n\n{VCS[run['arm']]}\n\n"
            f"Run the relevant tests before you land. When your change is on `main`, say DONE.")


RESOLVE = {
    "C": "resolve it in a fresh workspace (`../bin/fresh <name>`, then `cd ../<name>`) so that both their change "
         "and what is on `main` survive, run the relevant tests, land it with `../bin/resolve <id>...` from there",
}
RESOLVE_GIT = ("resolve the conflict in that workspace so that both their change and what is on `main` survive, run "
               "the relevant tests, land it with `../bin/land` from that workspace (`cd ../aN`)")


def resolver_prompt(run, k):
    return (f"You are the resolver for a team of {k} developers working on this repository at the same time. "
            f"When one of them cannot land a change, a ticket appears in `../queue/` naming their workspace and "
            f"what went wrong. For each open ticket: {RESOLVE.get(run['arm'], RESOLVE_GIT)}, then move the "
            f"ticket to `../queue/done/`. {VCS[run['arm']]}\n\n"
            f"There may be no tickets yet; check `../queue/` now and whenever you are told to. Say IDLE when no "
            f"ticket is open.")


# --- workspaces --------------------------------------------------------------

def tool(name, env):
    """The path of a tool: $ENV if set, else from PATH."""
    p = os.environ.get(env) or shutil.which(name)
    return str(pathlib.Path(p).resolve()) if p else None


def need_arm_tools(arm):
    tools = {}
    if arm == "C":
        m = tool("mochi", "MOCHI")
        out = subprocess.run([m, "help"], capture_output=True, text=True) if m else None
        if not out or "land" not in (out.stdout + out.stderr):
            raise SystemExit("prepare_run: arm C needs `mochi` with `land` (set $MOCHI or put it on PATH)")
        tools["mochi"] = m
        tools["mogi"] = tool("mogi", "MOGI") or str(pathlib.Path(m).with_name("mogi"))
        if sys.platform.startswith("linux"):
            tools["mochi_reads"] = tool("mochi-reads", "MOCHI_READS")
            if not tools["mochi_reads"]:
                raise SystemExit("prepare_run: arm C needs the read capture `mochi-reads` (set $MOCHI_READS)")
    if arm == "D" and not shutil.which("jj"):
        raise SystemExit("prepare_run: arm D needs jj on PATH")
    return tools


def make_repo(rd, src, base):
    sh("git", "clone", "-q", "--bare", "--no-tags", str(src), str(rd / "repo.git"))
    sh("git", "-C", str(rd / "repo.git"), "update-ref", "refs/heads/main", base)
    sh("git", "-C", str(rd / "repo.git"), "symbolic-ref", "HEAD", "refs/heads/main")


def make_mochi(rd, src, base, mochi):
    """Arm C: a Mochi repository whose first change is the base tree, with no .git in it."""
    root = rd / "mochi"
    (root / "base").mkdir(parents=True)
    tar = subprocess.run(["git", "-C", str(src), "archive", base], check=True, capture_output=True).stdout
    subprocess.run(["tar", "-x", "-C", str(root / "base")], input=tar, check=True)
    sh(mochi, "init", cwd=str(root))
    sh(mochi, "snapshot", "base", cwd=str(root))
    shutil.rmtree(root / "base")
    (root / "ws").mkdir()
    for d in ("bin", "queue"):
        (root / "ws" / d).symlink_to(pathlib.Path("..", "..", d))


def add_workspace(rd, arm, name, tools=None):
    ws = rd / name
    if arm in ("A", "B"):
        sh("git", "-C", str(rd / "repo.git"), "worktree", "add", "-q", "-b", name, str(ws), "main")
    elif arm == "C":
        out = json.loads(sh(tools["mochi"], "workspace", "new", name, "--base", "head", "--json", cwd=str(rd / "mochi")))
        if not out.get("ok"):
            raise SystemExit(f"prepare_run: mochi workspace new {name}: {out}")
        ws = rd / "mochi" / out["path"]
    elif arm == "D":
        if not (rd / "jj").exists():
            sh("jj", "git", "clone", "--colocate", str(rd / "repo.git"), str(rd / "jj"))
        sh("jj", "workspace", "add", "-r", "main", str(ws), cwd=str(rd / "jj"))
    return ws


def install_bin(rd, arm):
    b = rd / "bin"
    b.mkdir()
    tools = ["land", "handoff", "event", "status", "agent"] + {"B": ["mq"], "C": ["conflicts", "resolve", "fresh", "capture"]}.get(arm, [])
    for t in tools:
        p = b / t
        p.write_text(f"#!/bin/sh\nE1_RUN={rd} exec python3 {HERE / 'runtools.py'} {t} \"$@\"\n")
        p.chmod(0o755)
    if arm == "C":
        (rd / "nogit").mkdir()
        g = rd / "nogit" / "git"
        g.write_text(f"#!/bin/sh\nE1_RUN={rd} python3 {HERE / 'runtools.py'} event git_attempt args=\"$*\"\n"
                     "echo 'git: not available here; this is a Mochi workspace (use ../bin/land)' >&2\nexit 1\n")
        g.chmod(0o755)


def prepare(run_id, root, source=None, harness="opencode"):
    run = find_run(run_id)
    s = find_set(run["taskset"])
    tools = need_arm_tools(run["arm"])
    rd = root / run_id
    if rd.exists():
        raise SystemExit(f"prepare_run: {rd} exists")
    rd.mkdir(parents=True)
    if run["workload"] == "W1":
        tdir, url, base = cooperbench_task(s)
        tasks = w1_tasks(s)
        tests = {"kind": "cooperbench", "task_dir": str(tdir), "repo": s["repo"], "task_id": s["task_id"]}
    else:
        url, base = DJANGO, s["base"]
        tasks = w2_tasks(s) if run["workload"] == "W2" else w3_tasks(s)
        tests = {"kind": "django"}
    src = pathlib.Path(source) if source else cached_clone(root, url)
    if source:
        base = sh("git", "-C", str(src), "rev-parse", "HEAD")
    if run["arm"] == "C":
        make_mochi(rd, src, base, tools["mochi"])
    else:
        make_repo(rd, src, base)
    install_bin(rd, run["arm"])
    (rd / "queue" / "done").mkdir(parents=True)
    (rd / "prompts").mkdir()
    k = len(tasks)
    workspaces = {}
    for t in tasks:
        workspaces[t["agent"]] = str(add_workspace(rd, run["arm"], t["agent"], tools))
        (rd / "prompts" / f"{t['agent']}.md").write_text(agent_prompt(run, t, k))
    workspaces["resolver"] = str(add_workspace(rd, run["arm"], "resolver", tools))
    (rd / "prompts" / "resolver.md").write_text(resolver_prompt(run, k))
    if run["workload"] == "W2":
        ws = add_workspace(rd, run["arm"], "taskA", tools)
        import stale_scripts
        for t in tasks:
            stale_scripts.apply(ws, t["symbol"], t["mechanism"])
        if run["arm"] != "C":     # arm C: the lead lands it with ../bin/land, which snapshots the workspace
            sh("git", "-C", str(ws), "commit", "-qam", "task A: scripted breaking changes (STALE mechanisms)")
        workspaces["taskA"] = str(ws)
    meta = dict(run, agents=k, status="prepared", harness=harness, base=base, source=url,
                tasks=[{kk: v for kk, v in t.items() if kk != "text"} for t in tasks],
                tests=tests, workspaces=workspaces, tools=tools, prepared_at=time.time())
    json.dump(meta, open(rd / "run.json", "w"), indent=1)
    with open(rd / "events.jsonl", "a") as f:
        f.write(json.dumps({"ts": int(time.time() * 1000), "event": "prepared", "run": run_id}) + "\n")
    return rd


def default_root():
    return pathlib.Path("/root/e1runs") if os.access("/root", os.W_OK) else HERE / "e1runs"


if __name__ == "__main__":
    sys.path.insert(0, str(HERE))
    ap = argparse.ArgumentParser()
    ap.add_argument("run")
    ap.add_argument("--root", default=str(default_root()))
    ap.add_argument("--source")
    ap.add_argument("--harness", choices=("opencode", "claude"), default="opencode")
    a = ap.parse_args()
    print(prepare(a.run, pathlib.Path(a.root), a.source, a.harness))
