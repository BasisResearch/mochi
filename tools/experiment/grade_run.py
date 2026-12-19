#!/usr/bin/env python3
"""Grade a finished run into <run>/outcome.json (no model calls).

Per task, with `combined` = the final `main` and `solo` = the agent's own last
landed commit:
  passed        the task's tests pass on combined
  solo_passed   its tests pass on solo
  landed        it reached main with no conflict left: a `land` event for its workspace with no
                conflicts, or (arm C) a `resolve` from any workspace that resolved its landing L<change>
  silent_fault  landed with no conflict reported, solo_passed, and not passed  (H2)
Grading per workload:
  W1  CooperBench's own grader (cooperbench.eval.sandbox.run_patch_test, Docker
      backend): the feature's hidden tests on the diff from the base.
  W2  the STALE oracle test, run against the task's module, plus Django's tests
      for every touched module; task A must also still pass Django's tests.
  W3  the same oracle test, against the task's own new module.
  W0  a dry run (prepare_run.py --synthetic): the task's own `test` command.
  W4  (E2) one task for the whole run: w4/grade.py. `lake build` on the final main, and its C17
      facts against the original project's: statements unchanged, no sorry, standard axioms only.
Run-level: time from the first spawn to the last land, conflicts, handoffs, and
for arm C the stale flags scored against W2's ground truth (a flag on a task is
correct iff the task interferes: solo passes, combined fails).

Requires (on the machine that grades): Docker, and for W1 `uv pip install -e
data/cooperbench`; for W2/W3 Python with Django's test requirements.
Arm C has no git repository during the run. The grader makes one, <run>/export.git:
`main` from `mogi export` (the only git the arm sees), and the base and each solo
tree from `mochi workspace new grade-<x> --base <change>`, committed as they are.

A run that ends with main conflicted (arm C: `mogi export` refuses) has no combined tree:
final is null, final_conflicted is true, and every task fails on it.

Usage: grade_run.py RUN_DIR [--no-tests]   (--no-tests: events only, for the self-test)
"""
import json, os, pathlib, shutil, subprocess, sys, tempfile, textwrap

HERE = pathlib.Path(__file__).resolve().parent


OC_USER = "e1oc"


def own(rd, argv):
    """The command that runs ARGV on the run's repositories. Graded by root (W1 needs Docker), an opencode run's
    repositories are still its agents' (PREREG amendment 2026-12-18), and git obeys the configuration it finds
    in them: so as their user, never as root."""
    if os.geteuid() or pathlib.Path(rd).stat().st_uid != _uid(OC_USER):
        return list(argv)
    return ["setpriv", "--reuid", OC_USER, "--regid", OC_USER, "--init-groups", "--no-new-privs", "--inh-caps=-all",
            "--bounding-set=-all", "env", f"HOME=/home/{OC_USER}", "XDG_CONFIG_HOME=/nonexistent",
            "GIT_CONFIG_GLOBAL=/opt/e1oc/etc/gitconfig", *argv]


def _uid(name):
    import pwd
    try:
        return pwd.getpwnam(name).pw_uid
    except KeyError:
        return -1


def write_json(p, obj):
    """Write P without following a link an agent may have left there: a new file, moved into place, with
    the owner the run has."""
    tmp = p.with_name(p.name + f".{os.getpid()}.tmp")
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
    with os.fdopen(fd, "w") as f:
        json.dump(obj, f, indent=1)
        if os.geteuid() == 0:
            st = p.parent.stat()
            os.fchown(f.fileno(), st.st_uid, st.st_gid)
    os.replace(tmp, p)


def gitdir(rd):
    return rd / ("export.git" if (rd / "export.git").exists() else "repo.git")


def git(rd, *a):
    return subprocess.run(own(rd, ["git", "-C", str(gitdir(rd)), *a]), capture_output=True, text=True, check=True).stdout


def events(rd):
    """The harness's events and, in arm C, Mochi's own, in time order."""
    evs = []
    for f in (rd / "events.jsonl", rd / "mochi" / ".mochi" / "events.jsonl"):
        if f.exists():
            evs += [json.loads(l) for l in open(f) if l.strip()]
    return sorted(evs, key=lambda e: e.get("ts", 0))


def ws_of(e):
    return e.get("item_ws") or e.get("ws") or e.get("workspace")


# --- arm C: a git repository for grading -------------------------------------------

def tree_commit(g, tree, msg):
    """Commit the files of `tree` (without .mochi) into the bare repository `g`; return the commit."""
    idx = g / "grade.index"
    subprocess.run(own(g.parent, ["rm", "-f", str(idx)]), check=True)
    env = dict(os.environ, GIT_DIR=str(g), GIT_WORK_TREE=str(tree), GIT_INDEX_FILE=str(idx),
               GIT_AUTHOR_NAME="e1 grader", GIT_AUTHOR_EMAIL="grader@e1", GIT_COMMITTER_NAME="e1 grader",
               GIT_COMMITTER_EMAIL="grader@e1")
    run = lambda *a: subprocess.run(own(g.parent, ["git", *a]), env=env, capture_output=True, text=True, check=True).stdout.strip()
    run("add", "-A", "--", ".", ":!.mochi")
    return run("commit-tree", run("write-tree"), "-m", msg)


def mochi_tree(rd, meta, name, change):
    # regrading: drop this grader workspace from an earlier pass first
    subprocess.run(own(rd, [meta["tools"]["mochi"], "workspace", "rm", name, "--json"]), cwd=rd / "mochi", capture_output=True)
    out = subprocess.run(own(rd, [meta["tools"]["mochi"], "workspace", "new", name, "--base", str(change), "--json"]),
                         cwd=rd / "mochi", capture_output=True, text=True)
    res = json.loads(out.stdout)
    if not res.get("ok"):
        raise SystemExit(f"grade_run: mochi workspace new {name} --base {change}: {res}")
    return rd / "mochi" / res["path"]


def export_c(rd, meta, evs):
    """Make <run>/export.git: the base (change 1), `main` by `mogi export`, and for each landed
    change a solo commit. Returns (base commit, final commit, {change: commit})."""
    g = rd / "export.git"
    if not g.exists():
        subprocess.run(own(rd, ["git", "init", "-q", "--bare", str(g)]), check=True)
    base = tree_commit(g, mochi_tree(rd, meta, "grade-base", 1), "base (Mochi change 1)")
    out = subprocess.run(own(rd, [meta["tools"]["mogi"], "export", str(g), "--branch", "main", "--json"]),
                         cwd=rd / "mochi", capture_output=True, text=True)
    res = json.loads(out.stdout)
    if not res.get("ok") and "conflict" in str(res.get("error", "")):
        res = {"commit": None}        # the run ended with main conflicted: no combined tree passes
    elif not res.get("ok"):
        raise SystemExit(f"grade_run: mogi export: {res}")
    solo = {}
    for e in evs:
        if e.get("event") in ("land", "resolve") and "change" in e and e["change"] not in solo:
            name = f"grade-c{e['change']}"
            solo[e["change"]] = tree_commit(g, mochi_tree(rd, meta, name, e["change"]), f"Mochi change {e['change']}")
    return base, res["commit"], solo


# --- per-workload tests --------------------------------------------------------

def cooperbench_pass(meta, feature, patch):
    sys.path.insert(0, str(HERE / "data" / "cooperbench" / "src"))
    from cooperbench.eval.sandbox import run_patch_test
    r = run_patch_test(meta["tests"]["repo"], meta["tests"]["task_id"], feature, agent_patch=patch,
                       backend="docker", dataset_dir=str(HERE / "data" / "cooperbench" / "dataset"))
    return bool(r.get("passed")), r


def django_oracle(tree, module, oracle):
    """Run one STALE oracle assertion with `m` bound to `module` (a dotted path)."""
    test = textwrap.dedent(f"""
        import importlib, unittest
        class T(unittest.TestCase):
            def test_oracle(self):
                m = importlib.import_module({module!r})
                {oracle}
        if __name__ == "__main__":
            unittest.main()
    """)
    with tempfile.NamedTemporaryFile("w", suffix="_e1oracle.py", delete=False) as f:
        f.write(test)
    r = subprocess.run([sys.executable, f.name], cwd=tree, capture_output=True, text=True,
                       env={"PYTHONPATH": str(tree), "PATH": "/usr/bin:/bin:/usr/local/bin"})
    return r.returncode == 0, (r.stdout + r.stderr)[-2000:]


def django_suite(tree, labels):
    if not labels:
        return True, ""
    r = subprocess.run([sys.executable, "tests/runtests.py", "--parallel", "1", *sorted(set(labels))], cwd=tree,
                       capture_output=True, text=True)
    return r.returncode == 0, (r.stdout + r.stderr)[-3000:]


def suite_label(path):
    """Django's test module for a django/utils file, e.g. django/utils/text.py -> utils_tests.test_text."""
    p = pathlib.Path(path)
    return f"utils_tests.test_{p.stem}" if p.parts[:2] == ("django", "utils") and not p.stem.startswith("e1_") else None


def checkout(rd, commit):
    d = pathlib.Path(tempfile.mkdtemp(prefix="e1grade-"))
    subprocess.run(["git", "-C", str(gitdir(rd)), "worktree", "add", "-q", "--detach", str(d), commit], check=True)
    return d


def oracle_of(rd, task):
    """A W2/W3 task's oracle: in run.json for runs prepared before E2-iso, else sealed (RD/sealed, root's) and
    copied to RD/oracles.json by finish once the agents are stopped (PREREG amendment 2026-12-10)."""
    if "oracle" in task:
        return task["oracle"]
    for f in (rd / "oracles.json", rd / "sealed" / "oracles.json"):
        if f.exists():
            return json.load(open(f))[task["agent"]]
    raise SystemExit(f"grade_run: no oracle for {task['agent']} (finish copies RD/sealed/oracles.json to RD)")


def task_pass(rd, meta, task, commit):
    w = meta["workload"]
    if w == "W1":
        patch = git(rd, "diff", meta["grade_base"], commit)
        return cooperbench_pass(meta, task["feature"], patch)
    tree = checkout(rd, commit)
    if w == "W0":     # a dry run (synthetic/*.json): the task's own test command
        r = subprocess.run(["sh", "-c", task["test"]], cwd=tree, capture_output=True, text=True)
        return r.returncode == 0, (r.stdout + r.stderr)[-2000:]
    if w == "W2":
        mod = ".".join(task["symbol"].split(".")[:-1])
    else:
        mod = task["module"][:-3].replace("/", ".")
    ok, out = django_oracle(tree, mod, oracle_of(rd, task))
    touched = git(rd, "diff", "--name-only", meta["grade_base"], commit).split()
    sok, sout = django_suite(tree, [l for l in map(suite_label, touched) if l])
    return ok and sok, {"oracle": out, "suite": sout}


def quick_tests(meta, tree):
    """Arm B's merge-queue check: the oracle of every W2/W3 task present, Django's suites; W1: all features."""
    w = meta["workload"]
    if w == "W1":
        rd = pathlib.Path(tree).resolve()
        patch = subprocess.run(["git", "-C", str(tree), "diff", meta["base"], "HEAD"], capture_output=True, text=True).stdout
        res = [cooperbench_pass(meta, t["feature"], patch)[0] for t in meta["tasks"]]
        return any(res), json.dumps(res)
    labels = [l for l in map(suite_label, subprocess.run(["git", "-C", str(tree), "diff", "--name-only", meta["base"], "HEAD"],
                                                         capture_output=True, text=True).stdout.split()) if l]
    return django_suite(tree, labels)


# --- the run -------------------------------------------------------------------

def landings(mine, evs, arm):
    """The task's landings that left no conflict, as (time, change or commit) in time order: its
    clean lands, and in arm C each resolve that resolved one of its conflicted landings (the solo
    tree stays the task's own change)."""
    out = [(e["ts"], e.get("change") if arm == "C" else e.get("commit"))
           for e in mine if e["event"] == "land" and not e.get("conflicts")]
    if arm == "C":
        for e in mine:
            if e["event"] == "land" and e.get("conflicts"):
                r = next((r for r in evs if r["event"] == "resolve" and f"L{e['change']}" in r.get("resolved", [])), None)
                if r:
                    out.append((r["ts"], e["change"]))
    return sorted(out, key=lambda x: x[0])


def grade(rd, run_tests=True):
    meta = json.load(open(rd / "run.json"))
    arm = meta["arm"]
    evs = events(rd)
    if arm == "C":
        meta["grade_base"], final, solo = export_c(rd, meta, evs) if run_tests else (None, None, {})
    else:
        meta["grade_base"], final, solo = meta["base"], git(rd, "rev-parse", "main").strip(), {}
    if meta["workload"] == "W4":     # E2: the whole run is one task, graded by w4/grade.py
        sys.path.insert(0, str(HERE / "w4"))
        import grade as w4grade
        out = w4grade.grade_w4(rd, meta, evs, final, checkout, run_tests)
        write_json(rd / "outcome.json", out)
        if run_tests:
            m = json.load(open(rd / "run.json"))
            m["status"] = "graded"
            write_json(rd / "run.json", m)
        return out
    spawned = [e["ts"] / 1000 for e in evs if e["event"] == "spawned"]
    tasks = []
    for t in meta["tasks"]:
        ws = t["agent"]
        mine = [e for e in evs if ws_of(e) == ws]
        lands = landings(mine, evs, arm)
        if arm in ("A", "B"):
            conflicts = [e for e in mine if e["event"] == "conflict" or (e["event"] == "mq_failed" and e.get("why") != "conflict")]
        else:
            conflicts = [e for e in mine if e["event"] == "land" and e.get("conflicts")]
        row = {"agent": ws, "landed": bool(lands), "land_conflicts": len(conflicts),
               "handoffs": sum(e["event"] == "handoff" for e in mine),
               "landed_at": lands[-1][0] / 1000 if lands else None,
               "flagged": any(e["event"] == "flag" and e.get("flag") == "stale" for e in mine),
               "git_attempts": sum(e["event"] == "git_attempt" for e in mine)}
        if run_tests:
            last = (solo[lands[-1][1]] if arm == "C" else lands[-1][1]) if lands else None
            row["passed"] = task_pass(rd, meta, t, final)[0] if final else False
            row["solo_passed"] = task_pass(rd, meta, t, last)[0] if lands else False
            # a conflicted final main is a reported conflict, not a silent fault
            row["silent_fault"] = bool(final) and bool(lands) and not conflicts and row["solo_passed"] and not row["passed"]
            row["interferes"] = bool(final) and row["solo_passed"] and not row["passed"]
        tasks.append(row)
    out = {"run": meta["run"], "arm": arm, "workload": meta["workload"], "k": meta["k"],
           "taskset": meta["taskset"], "rep": meta["rep"], "harness": meta.get("harness"), "final": final,
           "final_conflicted": run_tests and final is None,
           "tasks": tasks,
           "features_landed": sum(r["landed"] for r in tasks),
           "conflicts": sum(r["land_conflicts"] for r in tasks),
           "handoffs": sum(e["event"] == "handoff" for e in evs),
           "interventions": sum(e["event"] == "intervention" for e in evs),
           "git_attempts": sum(e["event"] == "git_attempt" for e in evs),
           "wall_s": (max(r["landed_at"] for r in tasks if r["landed_at"]) - min(spawned))
                     if spawned and any(r["landed_at"] for r in tasks) else None,
           "all_landed": all(r["landed"] for r in tasks)}
    if run_tests:
        out["features_passed"] = sum(r["passed"] for r in tasks)
        out["silent_faults"] = sum(r["silent_fault"] for r in tasks)
        if arm == "C" and meta["workload"] == "W2":
            out["flags"] = {"tp": sum(r["flagged"] and r["interferes"] for r in tasks),
                            "fp": sum(r["flagged"] and not r["interferes"] for r in tasks),
                            "fn": sum(not r["flagged"] and r["interferes"] for r in tasks)}
    write_json(rd / "outcome.json", out)
    if run_tests:
        m = json.load(open(rd / "run.json"))
        m["status"] = "graded"
        write_json(rd / "run.json", m)
    return out


if __name__ == "__main__":
    rd = pathlib.Path(sys.argv[1]).resolve()
    print(json.dumps(grade(rd, "--no-tests" not in sys.argv), indent=1))
