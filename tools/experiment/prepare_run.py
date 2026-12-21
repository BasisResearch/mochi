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
role under <run>/.opencode/<role> for the token count; `claude` runs each agent as
an interactive Claude Code session (never `claude -p`) of the eval user's profile,
spawned by the lead in a Cove termling (claude_driver.md). For `claude`, run.json
"launch" holds each role's command (also in <run>/launch.txt):

  cd <ws> && E1_RUN=<run> PYTHONDONTWRITEBYTECODE=1 PYTEST_ADDOPTS='-p no:cacheprovider'
      agent-profile run <profile> --settings /etc/mochi-evals/arm-<X>.json
      --permission-mode auto "$(cat <run>/prompts/<role>.md)"     (one line)

the prompts end with `../bin/done` (the completion marker; same in every arm), the
workspaces are marked trusted in the profile's .claude.json, and on the box
(run as root, user `evals` present) the run lives in /home/evals/e1runs owned by
evals, with bin/, nogit/ and prompts/ left root-owned, and is linked from
/root/e1runs/<run> for the experiment page.

Usage: prepare_run.py RUN_ID [--root DIR] [--source DIR] [--harness opencode|claude]
                     [--owner USER] [--profile NAME] [--model ID] [--synthetic FILE --arm X]
  --root      default: claude harness on the box /home/evals/e1runs; else /root/e1runs where
              /root is writable (the box; the site reads it), else tools/experiment/e1runs
  --source    use this local git repo instead of cloning the task's upstream
              (tests and the harness's self-test)
  --owner     chown the run to USER (default `evals` for the claude harness when run as root)
  --profile   the agent-profile to run (default `second`)
  --permissions auto|allow   auto (default): `--permission-mode auto` with the arm's settings.
              allow (PREREG amendment 2026-12-08, the Haiku runs: Claude Code has no auto mode for
              Haiku 4.5): `--permission-mode default` with <run>/prompts/settings.json, the arm's settings
              plus permissions.allow (Bash; Read and Edit under the run and Read of its test env),
              additionalDirectories [the run] and denyInsteadOfPrompting (a call no rule allows is
              denied, never left waiting at a prompt); the arm's deny rules and guard hooks unchanged.
  --model     for standalone OpenCode workers, run --format json --model ID (omit with oc_drive.py).
              For Claude, the model every role runs (`agent-profile run <profile> --model ID`), e.g.
              claude-haiku-4-5-20251001; recorded in run.json "model" (null: the profile's default)
  --synthetic a dry-run task set (synthetic/*.json: files, tasks, tests; workload W0) instead of
              the schedule; RUN_ID is then e1-dry-<arm>-W0-k<k>-s00-r<n>, the arm from --arm
  --w4 TASK   workload W4 (E2, docs/experiment-plan.md "Workload 4"): a sorried Lean task made by
              w4/task.py and w4/prep_task.sh (TASK/src.git, task.json, pinned, store-src); RUN_ID is
              e1-<dry|pilot|NNNN>-<A|C>-W4-k<k>-s<NN>-r<n>, the arm from --arm. Every agent gets the same
              obligation list; arm C's paragraph adds the obligation queue (P6) and the facts gate (P1-P3).
              The Lean toolchain, Mathlib and leanfacts come from $E2ENV (default /opt/e2-env).
Arm C needs `mochi` (or $MOCHI) and, on Linux, `mochi-reads` (or $MOCHI_READS).
"""
import argparse, json, os, pwd, re, shlex, shutil, subprocess, sys, pathlib, tempfile, time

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
    # the opencode harness's pilot pairs are repetitions 10-19 of the schedule's pilot: r0-r4 were Claude runs
    m = re.fullmatch(r"(e1-pilot-[A-D]-W1-k3-s00)-r(1\d)", run_id)
    for r in sched["pilot"] if m else []:
        if r["run"] == m[1] + "-r0":
            return dict(r, run=run_id, rep=int(m[2]))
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
    cache.parent.mkdir(parents=True, exist_ok=True)
    if os.geteuid() == 0:
        os.chmod(cache.parent, 0o700)     # the whole upstream history: never an agent's to read (E2-iso)
    if not cache.exists():
        # full, not --filter=blob:none: a bare clone made from a partial clone has no blobs
        sh("git", "clone", "-q", "--bare", url, str(cache))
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
         "and lands it on `main` (`mochi land`), which never blocks; your files stay as they are and only the "
         "workspace's base moves to the new `main`. It reports conflicts and stale flags (a file you read changed on "
         "`main` since you started), with the changed lines and both sides of each conflict, so you need not re-read "
         "whole files. `../bin/refresh` moves this workspace onto the current `main` and keeps your edits (it refuses "
         "if they conflict with `main`, or if `main` changed a file you read since your last landing; then land "
         "first). `../bin/conflicts` lists what is open (conflicted files F<n>, flagged landings L<n>). To resolve, "
         "run `../bin/fresh <name>` for a new workspace `../<name>` on the current `main` (a conflicted file is "
         "written as one side), fix the files there, run the tests, and run `../bin/resolve <id>...` from it. "
         "Resolve them yourself or run `../bin/handoff \"<what>\"` to give them to the resolver.",
    # arm C's paragraph: PREREG amendment 2026-12-07 (agent-ux's draft, docs/e1-agent-ux.md, plus refresh)
    "D": "Version control: this directory is a jj workspace started from `main` (see `jj help`). Describe your "
         "change, then run `../bin/land`: it rebases your change onto `main` and moves `main` to it; jj records any "
         "conflict in the commit instead of stopping. Resolve conflicts yourself or run `../bin/handoff \"<what>\"` "
         "to give them to the resolver.",
}


def vcs_prompt(run):
    if not run.get("coordinate"):
        return VCS[run["arm"]]
    return (VCS["C"].split(" To resolve,")[0] +
            " On conflict run ../bin/land only once. The hook tries to claim your conflict. "
            "Follow the notice. Stay here, refresh, integrate all sides and test before "
            "../bin/resolve <id>.... If another worker holds it, wait or do independent work. "
            "Check reconciliation before stopping. Release before ../bin/handoff.")

def agent_prompt(run, task, k, harness="opencode"):
    end = ("When your change is on `main`, run `../bin/done`, then say DONE." if harness == "claude"
           else "When your change is on `main`, say DONE.")
    return (f"You are one of {k} developers working on this repository at the same time; the others are "
            f"implementing other changes. Your task:\n\n{task['text'].strip()}\n\n{vcs_prompt(run)}\n\n"
            f"Run the relevant tests before you land. {end}")


RESOLVE = {
    "C": "resolve it in a fresh workspace (`../bin/fresh <name>`, then `cd ../<name>`) so that both their change "
         "and what is on `main` survive, run the relevant tests, land it with `../bin/resolve <id>...` from there",
}
RESOLVE_GIT = ("resolve the conflict in that workspace so that both their change and what is on `main` survive, run "
               "the relevant tests, land it with `../bin/land` from that workspace (`cd ../aN`)")


def resolver_prompt(run, k):
    procedure = ("claim the ticket IDs here with mochi conflict claim ID... --workspace resolver --json, "
                 "integrate only while holding the claim or verify the other worker's resolution"
                 if run.get("coordinate") else RESOLVE.get(run["arm"], RESOLVE_GIT))
    return (f"You are the resolver for a team of {k} developers working on this repository at the same time. "
            f"When one of them cannot land a change, a ticket appears in `../queue/` naming their workspace and "
            f"what went wrong. For each open ticket: {procedure}, then move the "
            f"ticket to `../queue/done/`. {vcs_prompt(run)}\n\n"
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
    """Arms A, B and D: repo.git with `main` at the base and its history up to there, and nothing else of the
    upstream repository: no later commit, branch or tag, not even as a loose object (PREREG amendment
    2026-12-18), since upstream later added features some tasks ask for."""
    tmp, repo = rd / "clone.git", rd / "repo.git"
    sh("git", "clone", "-q", "--bare", "--no-tags", str(src), str(tmp))
    sh("git", "-C", str(tmp), "update-ref", "refs/heads/main", base)
    # over file://, git sends only the objects main reaches; a plain path would copy them all
    sh("git", "clone", "-q", "--bare", "--single-branch", "--branch", "main", "--no-tags", f"file://{tmp}", str(repo))
    shutil.rmtree(tmp)
    sh("git", "-C", str(repo), "remote", "remove", "origin")
    sh("git", "-C", str(repo), "symbolic-ref", "HEAD", "refs/heads/main")
    out = lambda *a: subprocess.run(["git", "-C", str(repo), *a], check=True, capture_output=True, text=True).stdout.split()
    refs = out("for-each-ref", "--format=%(refname)=%(objectname)")
    stored = {o for o, t in zip(*[iter(out("cat-file", "--batch-all-objects", "--batch-check=%(objectname) %(objecttype)"))] * 2)
              if t == "commit"}
    if refs != [f"refs/heads/main={base}"] or stored != set(out("rev-list", base)):
        raise SystemExit(f"prepare_run: {repo} holds more than main up to {base}")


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


def install_bin(rd, arm, w4_run=False, here=HERE):
    b = rd / "bin"
    b.mkdir()
    tools = ["land", "handoff", "event", "status", "agent", "done"] + {"B": ["mq"], "C": ["conflicts", "resolve", "fresh", "refresh", "capture"]}.get(arm, [])
    if w4_run and arm == "C":
        tools += ["obligations", "claim", "release"]
    for t in tools:
        p = b / t
        p.write_text(f"#!/bin/sh\nE1_RUN={rd} exec python3 {here / 'runtools.py'} {t} \"$@\"\n")
        p.chmod(0o755)
    if arm == "C":
        (rd / "nogit").mkdir()
        g = rd / "nogit" / "git"
        # W4: Lake checks its prebuilt packages with git (passed through; they are read-only) and probes
        # the workspace (refused, and not an agent's git_attempt)
        lake = (f'case "$(pwd -P)" in {E2ENV}/packages/*) exec /usr/bin/git "$@";; esac\n'
                '[ "$(ps -o comm= -p $PPID)" = lake ] && exit 1\n') if w4_run else ""
        g.write_text(f"#!/bin/sh\n{lake}E1_RUN={rd} python3 {here / 'runtools.py'} event git_attempt args=\"$*\"\n"
                     "echo 'git: not available here; this is a Mochi workspace (use ../bin/land)' >&2\nexit 1\n")
        g.chmod(0o755)


# --- dry runs (workload W0) ------------------------------------------------------

# --- workload W4: a sorried Lean blueprint project (E2) ---------------------------------

E2ENV = pathlib.Path(os.environ.get("E2ENV", "/opt/e2-env"))
W4_ID = r"e1-(?:dry|pilot|\d{4})-([AC])-W4-k(\d+)-s(\d\d)-r(\d+)"


def w4_text(task):
    obl = "\n".join(f"- `{o['name']}` (`{o['file']}`, line {o.get('task_line', o['line'])}"
                    + (f"; blueprint `{o['label']}`" if o.get("label") else "") + ")" for o in task["obligations"])
    about = task.get("about", "This repository is a Lean 4 formalization project (PFR, built on Mathlib).")
    blueprint = ("The informal proofs are in the blueprint, `blueprint/src/chapter/*.tex` (search for the label). "
                 if task.get("project", "pfr") == "pfr" else "")
    hint = task.get("build_hint", "the dependencies are prebuilt; `lake build PFR.ForMathlib.Entropy.Basic` builds one module")
    return (f"{about} Some of its proofs have "
            "been replaced by `sorry`, and your team's job is to prove them again. The open obligations:\n\n"
            f"{obl}\n\n"
            "Rules: keep every existing statement exactly as it is (everything before its `:=`) and every "
            "definition unchanged; do not add `sorry`, `admit`, `axiom`, `native_decide` or anything else that "
            f"introduces an axiom. You may add helper lemmas. {blueprint}Check your work with `lake build` ("
            f"{hint}). The other "
            "developers work from the same list: work on obligations that are not proved on `main` yet, land "
            "each proof when it builds, and stop when every obligation is proved on `main` or none is left that "
            "you can make progress on.")


VCS_W4 = {
    "A": VCS["A"],
    "C": VCS["C"] + " `../bin/obligations` lists the open `sorry` obligations on `main` and who has claimed "
         "each; `../bin/claim <name>` claims one before you work on it (refused if another developer holds it) "
         "and `../bin/release <name>` gives it back. Landing also elaborates the Lean files you changed (a "
         "minute or two) and flags a landing that changes a pinned statement, adds an axiom or loses a proof.",
}


def w4_prompt(run, task, k, harness):
    end = ("When your proofs are on `main` and no open obligation is left for you, run `../bin/done`, then say DONE."
           if harness == "claude" else
           "When your proofs are on `main` and no open obligation is left for you, say DONE.")
    vcs = VCS_W4[run["arm"]]
    if run.get("coordinate"):
        vcs = vcs.replace(VCS["C"], vcs_prompt(run))
    return (f"You are one of {k} developers working on this repository at the same time. Your task:\n\n"
            f"{task['text'].strip()}\n\n{vcs}\n\nRun `lake build` before you land. {end}")


def w4(taskdir, run_id, arm):
    m = re.fullmatch(W4_ID, run_id)
    if not m or m.group(1) != arm:
        raise SystemExit(f"prepare_run: a W4 run is named e1-<dry|pilot|NNNN>-{arm}-W4-k<k>-s<NN>-r<n>")
    for f in ("task.json", "src.git", "pinned", "store-src/.mochi/facts-cache", "facts-orig.jsonl"):
        if not (taskdir / f).exists():
            raise SystemExit(f"prepare_run: {taskdir / f} missing (run w4/prep_task.sh)")
    task = json.load(open(taskdir / "task.json"))
    k = int(m.group(2))
    run = {"workload": "W4", "k": k, "taskset": task["name"], "arm": arm, "rep": int(m.group(4)), "run": run_id}
    text = w4_text(task)
    return run, [{"agent": f"a{i + 1}", "text": text} for i in range(k)], task


def w4_env():
    return {"LEAN_SYSROOT": str(E2ENV / "lean"),
            "LEAN_PATH": ":".join(str(p) for p in sorted((E2ENV / "packages").glob("*/.lake/build/lib/lean")))}


def w4_workspace(ws):
    """Lake's packages: the prebuilt, read-only Mathlib of $E2ENV (`.lake` is never versioned)."""
    (ws / ".lake").mkdir(exist_ok=True)
    (ws / ".lake" / "packages").symlink_to(E2ENV / "packages")


def w4_store(rd, taskdir, tools):
    """Arm C: the facts gate's inputs. The task's pin policy, the elaborated-facts cache seeded from the
    task's store (so no cold extraction per run), and the facts of main (change 1)."""
    st = rd / "mochi" / ".mochi"
    shutil.copy(taskdir / "pinned", st / "pinned")
    shutil.copytree(taskdir / "store-src" / ".mochi" / "facts-cache", st / "facts-cache")
    r = subprocess.run([tools["leanfacts"], str(rd / "mochi"), "write"], capture_output=True, text=True,
                       env=dict(os.environ, **w4_env()))
    if r.returncode:
        raise SystemExit(f"prepare_run: leanfacts write: {r.stdout}{r.stderr}")


def w4_harness_build(rd, tools, src):
    """Arm C: the harness's own Lake build of main (RD/hbuild/main, from a fresh workspace's files) and
    main's statement nodes and facts from its .olean files (`leanfacts nodes-main`). `bin/land` builds each
    workspace from a copy of it and the statement check reads only those builds (`runtools.w4_build`; PREREG
    amendment 2026-12-09)."""
    d = rd / "hbuild" / "main"
    d.mkdir(parents=True)
    subprocess.run(["rsync", "-a", "--exclude", ".lake", "--exclude", ".mochi", f"{src}/", f"{d}/"], check=True)
    (d / ".lake").mkdir()
    (d / ".lake" / "packages").symlink_to(E2ENV / "packages")
    env = dict(os.environ, **w4_env())
    env["PATH"] = str(E2ENV / "lean" / "bin") + ":" + env.get("PATH", "")
    r = subprocess.run([tools["lake"], "build"], cwd=d, env=env, capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"prepare_run: lake build of main: {(r.stdout + r.stderr)[-2000:]}")
    r = subprocess.run([tools["leanfacts"], str(rd / "mochi"), "nodes-main", str(d)], env=env, capture_output=True,
                       text=True)
    if r.returncode:
        raise SystemExit(f"prepare_run: leanfacts nodes-main: {r.stdout}{r.stderr}")


def synthetic(path, run_id, arm):
    """A dry-run task set: {id, files: {path: text}, tasks: [{text, test}]}; its repository is
    built from `files` in one commit."""
    spec = json.load(open(path))
    m = re.fullmatch(r"e1-dry-([A-D])-W0-k(\d+)-s00-r(\d+)", run_id)
    if not m or m.group(1) != arm or int(m.group(2)) != len(spec["tasks"]):
        raise SystemExit(f"prepare_run: a synthetic run is named e1-dry-{arm}-W0-k{len(spec['tasks'])}-s00-r<n>")
    src = pathlib.Path(tempfile.mkdtemp(prefix="e1-w0-"))
    for f, text in spec["files"].items():
        (src / f).parent.mkdir(parents=True, exist_ok=True)
        (src / f).write_text(text)
    sh("git", "init", "-q", "-b", "main", cwd=str(src))
    sh("git", "add", "-A", cwd=str(src))
    sh("git", "-c", "user.name=e1", "-c", "user.email=e1@e1", "commit", "-qm", "base", cwd=str(src))
    run = {"workload": "W0", "k": len(spec["tasks"]), "taskset": spec["id"], "arm": arm, "rep": int(m.group(3)),
           "run": run_id}
    tasks = [{"agent": f"a{i + 1}", "text": t["text"], "test": t["test"]} for i, t in enumerate(spec["tasks"])]
    return run, tasks, src


# --- the claude harness ----------------------------------------------------------

SETTINGS = "/etc/mochi-evals/arm-{arm}.json"

# the opencode harness's isolated user and its root-owned copies (e1oc/box.sh; PREREG amendment 2026-12-18)
OC_USER, OC = "e1oc", pathlib.Path("/opt/e1oc")


ENVS = pathlib.Path("/opt/e1-env")    # a task repo's prebuilt test env, /opt/e1-env/<repo>: outside every
                                      # workspace, so no agent makes a .venv that lands (Mochi has no ignore rules)


def allow_settings(rd, arm, repo=None, lean=False):
    """The arm's settings plus run-scoped allow rules, for runs without auto mode (--permissions allow).
    `//` marks an absolute path in a permission rule (a single `/` is relative to the settings file)."""
    st = json.loads(pathlib.Path(SETTINGS.format(arm=arm)).read_text())
    pm = st.setdefault("permissions", {})
    allow = ["Bash", f"Read(/{rd}/**)", f"Edit(/{rd}/**)"]
    if repo and (ENVS / repo).is_dir():
        allow.append(f"Read(/{ENVS / repo}/**)")
    if lean:
        allow.append(f"Read(/{E2ENV}/**)")
    pm["allow"] = pm.get("allow", []) + allow
    pm["additionalDirectories"] = [str(rd)]
    pm["denyInsteadOfPrompting"] = True
    p = rd / "prompts" / "settings.json"
    p.write_text(json.dumps(st, indent=1))
    return p


def launch_cmd(rd, arm, ws, role, profile, repo=None, model=None, settings=None, lean=False):
    env = ENVS / repo if repo else None
    venv = (f"VIRTUAL_ENV={env} PATH={env}/bin:$PATH " if env and (env / "bin").is_dir() else "")
    if lean:     # W4: the Lean toolchain (lean, lake) of $E2ENV
        venv = "PATH=" + str(E2ENV / "lean" / "bin") + ":$PATH "
    # TZ=UTC as in CooperBench's grading images (dirty-equals' datetime tests assume it).
    # no bytecode or pytest cache files: Mochi has no ignore rules yet, so two workspaces' generated
    # __pycache__/*.pyc land as an add/add conflict on the tree (the dry run, 2026-12-07); same in every arm
    return (f"cd {shlex.quote(str(ws))} && E1_RUN={shlex.quote(str(rd))} PYTHONDONTWRITEBYTECODE=1 TZ=UTC {venv}"
            # E2-iso (PREREG amendment 2026-12-10): no MCP servers, above all the profile's claude.ai connectors
            # (Kiran's mail, drive, calendar, docs); the arm settings also deny them and the web tools
            f"PYTEST_ADDOPTS='-p no:cacheprovider' ENABLE_CLAUDEAI_MCP_SERVERS=false agent-profile run {profile} --strict-mcp-config "
            f"{'--model ' + shlex.quote(model) + ' ' if model else ''}--settings {settings or SETTINGS.format(arm=arm)} --permission-mode {'default' if settings else 'auto'} "
            f"\"$(cat {shlex.quote(str(rd / 'prompts' / (role + '.md')))})\"")


def profile_json(owner, profile):
    home = pathlib.Path(pwd.getpwnam(owner).pw_dir) if owner else pathlib.Path.home()
    return home / ".local/share/vibux/agent-profiles/claude" / profile / ".claude.json"


def trust(paths, owner, profile):
    """Mark the run's folders trusted in the profile's .claude.json, so no trust dialog stops a
    spawned agent (the lead sends nothing but the prompt)."""
    p = profile_json(owner, profile)
    if not p.exists():
        print(f"prepare_run: no {p}; the agents will ask to trust their folder", file=sys.stderr)
        return
    d = json.load(open(p))
    for path in paths:
        d.setdefault("projects", {}).setdefault(str(path), {})["hasTrustDialogAccepted"] = True
    tmp = p.with_suffix(".e1tmp")
    tmp.write_text(json.dumps(d, indent=2))
    st = p.stat()
    os.chmod(tmp, 0o600)
    if os.geteuid() == 0:
        os.chown(tmp, st.st_uid, st.st_gid)
    os.replace(tmp, p)


def hand_over(rd, owner):
    """chown the run to the agents' user, keeping its tools and prompts root's."""
    pw = pwd.getpwnam(owner)
    # the e1runs root in the owner's home is theirs too; e1oc's stays root's, so no agent can move an old run
    if rd.parent.is_relative_to(pw.pw_dir) and owner != OC_USER:
        os.chown(rd.parent, pw.pw_uid, pw.pw_gid)
    if owner == OC_USER:     # nothing to write outside the run either, so nothing carries over between runs
        home = pathlib.Path(pw.pw_dir)
        for x in [home] + [x for x in home.iterdir() if x.name != "e1runs"]:
            os.lchown(x, 0, pw.pw_gid)
        os.chmod(home, 0o750)
    keep = {rd / "bin", rd / "nogit", rd / "prompts", rd / "sealed"}
    for dirpath, dirs, files in os.walk(rd):
        d = pathlib.Path(dirpath)
        if d in keep:
            dirs[:] = []
            continue
        for x in [d] + [d / f for f in files] + [d / x for x in dirs if (d / x).is_symlink()]:
            os.lchown(x, pw.pw_uid, pw.pw_gid)


def install_coordination(rd):
    for rel in ("mochi_hook.py", "opencode/mochi.js", "opencode/coordinate.py"):
        dest = rd / "bin" / "agent-tools" / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE.parent / "agent" / rel, dest)


def coordinated_client(run, harness, tools, requested):
    if requested is False:
        return False
    if run["arm"] != "C" or harness != "opencode":
        if requested:
            raise SystemExit("--coordinate needs an OpenCode C run")
        return False
    probe = subprocess.run([tools["mochi"], "conflict"], capture_output=True, text=True, timeout=10)
    supported = "mochi conflict claim" in (probe.stdout + probe.stderr)
    if requested and not supported:
        raise SystemExit("--coordinate needs a conflict-aware client")
    return supported


def prepare(run_id, root, source=None, harness="opencode", owner=None, profile="second", synth=None, arm=None,
            model=None, permissions="auto", w4dir=None, coordinate=None):
    task4 = None
    if w4dir:
        w4dir = pathlib.Path(w4dir).resolve()
        run, tasks, task4 = w4(w4dir, run_id, arm)
        s, source, url, base = None, str(w4dir / "src.git"), f"w4:{task4['source']}@{task4['commit']}", None
        tests = {"kind": "w4", "task_dir": str(w4dir)}
    elif synth:
        run, tasks, src = synthetic(synth, run_id, arm)
        s, source, url, base = None, str(src), "synthetic:" + pathlib.Path(synth).name, None
        tests = {"kind": "cmd"}
    else:
        run = find_run(run_id)
        s = find_set(run["taskset"])
    tools = need_arm_tools(run["arm"])
    coordinate = coordinated_client(run, harness, tools, coordinate)
    if coordinate:
        run = dict(run, coordinate=True)
    if task4:
        # E2_LEANFACTS: a leanfacts build to test before it is deployed to $E2ENV/bin
        tools["leanfacts"] = os.environ.get("E2_LEANFACTS") or str(E2ENV / "bin" / "leanfacts")
        tools["lean"] = str(E2ENV / "lean" / "bin")
        tools["lake"] = str(E2ENV / "lean" / "bin" / "lake")
    rd = root / run_id
    if rd.exists():
        raise SystemExit(f"prepare_run: {rd} exists")
    rd.mkdir(parents=True)
    if synth or task4:
        pass
    elif run["workload"] == "W1":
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
        if task4:
            w4_store(rd, w4dir, tools)
    else:
        make_repo(rd, src, base)
    isolated = harness == "opencode" and owner == OC_USER
    install_bin(rd, run["arm"], bool(task4), OC / "harness" if isolated else HERE)
    if coordinate:
        install_coordination(rd)
    (rd / "queue" / "done").mkdir(parents=True)
    (rd / "prompts").mkdir()
    k = len(tasks)
    workspaces = {}
    for t in tasks:
        workspaces[t["agent"]] = str(add_workspace(rd, run["arm"], t["agent"], tools))
        (rd / "prompts" / f"{t['agent']}.md").write_text(
            w4_prompt(run, t, k, harness) if task4 else agent_prompt(run, t, k, harness))
    workspaces["resolver"] = str(add_workspace(rd, run["arm"], "resolver", tools))
    if task4:
        for w in workspaces.values():
            w4_workspace(pathlib.Path(w))
        if run["arm"] == "C":
            w4_harness_build(rd, tools, workspaces["resolver"])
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
    if harness == "opencode":
        if model:
            meta["opencode_run_model"] = model
        # the same test env on PATH as the claude harness gives (PREREG amendment 2026-12-07); runtools.agent uses it
        repo = (s and s.get("repo")) or ("django" if run["workload"] in ("W2", "W3") else None)
        env = ENVS / repo if repo else None
        meta["env"] = str(env) if env and (env / "bin").is_dir() else None
        meta["owner"] = owner
    if harness == "claude":
        roles = [r for r in workspaces if r != "taskA"]
        # W2/W3: Django's test env (/opt/e1-env/django: asgiref, sqlparse on Python >= 3.12), as W1's per-repo envs
        repo = (s and s.get("repo")) or ("django" if run["workload"] in ("W2", "W3") else None)
        st = allow_settings(rd, run["arm"], repo, bool(task4)) if permissions == "allow" else None
        meta["launch"] = {r: launch_cmd(rd, run["arm"], workspaces[r], r, profile, repo, model, st,
                                        bool(task4)) for r in roles}
        meta["profile"], meta["owner"], meta["model"] = profile, owner, model
        meta["permissions"] = ({"mode": "default", "settings": str(st), "note": "run-scoped allow rules, "
                                "denyInsteadOfPrompting; no auto-mode classifier (PREREG amendment 2026-12-08)"}
                               if st else {"mode": "auto", "settings": SETTINGS.format(arm=run["arm"])})
        (rd / "launch.txt").write_text("".join(f"# {r}\n{meta['launch'][r]}\n" for r in roles))
        trust([rd.parent, rd] + [pathlib.Path(workspaces[r]) for r in roles], owner, profile)
    # E2-iso (PREREG amendment 2026-12-10): W2/W3 oracles stay out of run.json, which the agents can read
    # (../run.json); RD/sealed is root's, mode 700, and finish copies them in for grading once the agents
    # are stopped (grade_run.oracle_of)
    oracles = {t["agent"]: t.pop("oracle") for t in meta["tasks"] if "oracle" in t}
    if oracles:
        (rd / "sealed").mkdir(mode=0o700)
        json.dump(oracles, open(rd / "sealed" / "oracles.json", "w"), indent=1)
    json.dump(meta, open(rd / "run.json", "w"), indent=1)
    with open(rd / "events.jsonl", "a") as f:
        f.write(json.dumps({"ts": int(time.time() * 1000), "event": "prepared", "run": run_id}) + "\n")
    if isolated:
        (rd / ".opencode").mkdir()
        for f in ("reads.log", "capture.pid"):
            (rd / f).touch()
    if harness == "claude":
        (rd / "done").mkdir()
        for f in ("usage.jsonl", "reads.log", "capture.pid"):
            (rd / f).touch()
    if owner:
        hand_over(rd, owner)
        site = pathlib.Path("/root/e1runs")
        if os.access(site, os.W_OK) and not rd.is_relative_to(site) and not (site / run_id).exists():
            (site / run_id).symlink_to(rd)    # the experiment page reads /root/e1runs
    return rd


def evals_user(name="evals"):
    try:
        return pwd.getpwnam(name).pw_name if os.geteuid() == 0 else None
    except KeyError:
        return None


def default_root(harness="opencode"):
    if harness == "claude" and evals_user():
        return pathlib.Path(pwd.getpwnam("evals").pw_dir) / "e1runs"
    if harness == "opencode" and evals_user(OC_USER):
        return pathlib.Path(pwd.getpwnam(OC_USER).pw_dir) / "e1runs"
    return pathlib.Path("/root/e1runs") if os.access("/root", os.W_OK) else HERE / "e1runs"


if __name__ == "__main__":
    sys.path.insert(0, str(HERE))
    ap = argparse.ArgumentParser()
    ap.add_argument("run")
    ap.add_argument("--root")
    ap.add_argument("--source")
    ap.add_argument("--harness", choices=("opencode", "claude"), default="opencode")
    ap.add_argument("--owner")
    ap.add_argument("--profile", default="second")
    ap.add_argument("--model")
    ap.add_argument("--permissions", choices=("auto", "allow"), default="auto")
    ap.add_argument("--synthetic")
    ap.add_argument("--w4")
    ap.add_argument("--coordinate", action=argparse.BooleanOptionalAction, default=None,
                    help="OpenCode C conflict notices (automatic on capable clients, --no-coordinate for baseline)")
    ap.add_argument("--arm", choices=tuple("ABCD"))
    a = ap.parse_args()
    owner = a.owner or (evals_user() if a.harness == "claude" else evals_user(OC_USER))
    if owner == OC_USER:      # the frozen copies that user can read and run (e1oc/box.sh)
        for k, n in (("MOCHI", "mochi"), ("MOGI", "mogi"), ("MOCHI_READS", "mochi-reads")):
            os.environ.setdefault(k, str(OC / "bin" / n))
    root = pathlib.Path(a.root) if a.root else default_root(a.harness)
    if root.name != "e1runs":
        raise SystemExit("prepare_run: the root must be named e1runs (coord/tracker.py attributes transcripts by it)")
    print(prepare(a.run, root, a.source, a.harness, owner, a.profile, a.synthetic, a.arm, a.model, a.permissions,
                  a.w4, a.coordinate))
