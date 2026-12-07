#!/usr/bin/env python3
"""Materialise one run of the schedule: its repository, one workspace per agent
and one for the resolver, the prompts, and the run's tools.

  <root>/<run>/run.json          what the run is (arm, workload, task set, base, tests)
  <root>/<run>/repo.git          the run's repository; `main` starts at the base
  <root>/<run>/a1 .. a<k>        the agents' workspaces (each agent's cwd)
  <root>/<run>/resolver          the resolver's workspace
  <root>/<run>/taskA             W2 only: the scripted breaking changes, committed, for the lead to land
  <root>/<run>/prompts/*.md      each termling's first message
  <root>/<run>/bin/land          land the workspace's change on main (per arm; logs events)
  <root>/<run>/bin/handoff       give a conflict to the resolver (same in every arm)
  <root>/<run>/queue/            the resolver's tickets
  <root>/<run>/events.jsonl      everything that happened, with times

Arms: A git worktrees, agents rebase; B git with a merge queue (bin/mq) that
rebases, tests and fast-forwards; C Mochi workspaces (needs board task C13:
`mochi land`, `mochi conflicts`); D jj workspaces. Only the version-control
paragraph of the prompts and bin/land differ between arms.

Usage: prepare_run.py RUN_ID [--root DIR] [--source DIR]
  --source  use this local git repo instead of cloning the task's upstream
            (tests and the harness's self-test)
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
    "C": "Version control: this directory is a Mochi workspace started from `main` (see `mochi help`). Snapshot "
         "your work with `mochi snapshot`, then run `../bin/land`: it lands your change on `main` with `mochi land`, "
         "which never blocks; it reports conflicts and stale flags (something you read changed on `main` since you "
         "started). Resolve them yourself or run `../bin/handoff \"<what>\"` to give them to the resolver.",
    "D": "Version control: this directory is a jj workspace started from `main` (see `jj help`). Describe your "
         "change, then run `../bin/land`: it rebases your change onto `main` and moves `main` to it; jj records any "
         "conflict in the commit instead of stopping. Resolve conflicts yourself or run `../bin/handoff \"<what>\"` "
         "to give them to the resolver.",
}


def agent_prompt(run, task, k):
    return (f"You are one of {k} developers working on this repository at the same time; the others are "
            f"implementing other changes. Your task:\n\n{task['text'].strip()}\n\n{VCS[run['arm']]}\n\n"
            f"Run the relevant tests before you land. When your change is on `main`, say DONE.")


def resolver_prompt(run, k):
    return (f"You are the resolver for a team of {k} developers working on this repository at the same time. "
            f"When one of them cannot land a change, a ticket appears in `../queue/` naming their workspace and "
            f"what went wrong. For each open ticket: resolve the conflict in that workspace so that both their "
            f"change and what is on `main` survive, run the relevant tests, land it with `../bin/land` from that "
            f"workspace (`cd ../aN`), then move the ticket to `../queue/done/`. {VCS[run['arm']]}\n\n"
            f"There may be no tickets yet; check `../queue/` now and whenever you are told to. Say IDLE when no "
            f"ticket is open.")


# --- workspaces --------------------------------------------------------------

def need_arm_tools(arm):
    if arm == "C":
        out = subprocess.run(["mochi", "help"], capture_output=True, text=True) if shutil.which("mochi") else None
        if not out or "land" not in (out.stdout + out.stderr):
            raise SystemExit("prepare_run: arm C needs `mochi land` and `mochi conflicts` (board task C13)")
    if arm == "D" and not shutil.which("jj"):
        raise SystemExit("prepare_run: arm D needs jj on PATH")


def make_repo(rd, src, base):
    sh("git", "clone", "-q", "--bare", "--no-tags", str(src), str(rd / "repo.git"))
    sh("git", "-C", str(rd / "repo.git"), "update-ref", "refs/heads/main", base)
    sh("git", "-C", str(rd / "repo.git"), "symbolic-ref", "HEAD", "refs/heads/main")


def add_workspace(rd, arm, name):
    ws = rd / name
    if arm in ("A", "B"):
        sh("git", "-C", str(rd / "repo.git"), "worktree", "add", "-q", "-b", name, str(ws), "main")
    elif arm == "C":
        sh("mochi", "workspace", "add", str(ws), "--from", "main", cwd=str(rd))   # C13 interface
    elif arm == "D":
        if not (rd / "jj").exists():
            sh("jj", "git", "clone", "--colocate", str(rd / "repo.git"), str(rd / "jj"))
        sh("jj", "workspace", "add", "-r", "main", str(ws), cwd=str(rd / "jj"))
    return ws


def install_bin(rd):
    b = rd / "bin"
    b.mkdir()
    for tool in ("land", "handoff", "mq", "event"):
        p = b / tool
        p.write_text(f"#!/bin/sh\nexec python3 {HERE / 'runtools.py'} {tool} \"$@\"\n")
        p.chmod(0o755)


def prepare(run_id, root, source=None):
    run = find_run(run_id)
    s = find_set(run["taskset"])
    need_arm_tools(run["arm"])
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
    make_repo(rd, src, base)
    install_bin(rd)
    (rd / "queue" / "done").mkdir(parents=True)
    (rd / "prompts").mkdir()
    k = len(tasks)
    for t in tasks:
        add_workspace(rd, run["arm"], t["agent"])
        (rd / "prompts" / f"{t['agent']}.md").write_text(agent_prompt(run, t, k))
    add_workspace(rd, run["arm"], "resolver")
    (rd / "prompts" / "resolver.md").write_text(resolver_prompt(run, k))
    if run["workload"] == "W2":
        ws = add_workspace(rd, run["arm"], "taskA")
        import stale_scripts
        for t in tasks:
            stale_scripts.apply(ws, t["symbol"], t["mechanism"])
        sh("git", "-C", str(ws), "commit", "-qam", "task A: scripted breaking changes (STALE mechanisms)")
    meta = dict(run, base=base, source=url, tasks=[{kk: v for kk, v in t.items() if kk != "text"} for t in tasks],
                tests=tests, prepared_at=time.time())
    json.dump(meta, open(rd / "run.json", "w"), indent=1)
    with open(rd / "events.jsonl", "a") as f:
        f.write(json.dumps({"t": time.time(), "ev": "prepared", "run": run_id}) + "\n")
    return rd


if __name__ == "__main__":
    sys.path.insert(0, str(HERE))
    ap = argparse.ArgumentParser()
    ap.add_argument("run")
    ap.add_argument("--root", default=str(HERE / "e1runs"))
    ap.add_argument("--source")
    a = ap.parse_args()
    print(prepare(a.run, pathlib.Path(a.root), a.source))
