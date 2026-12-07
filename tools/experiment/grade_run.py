#!/usr/bin/env python3
"""Grade a finished run into <run>/outcome.json (no model calls).

Per task, with `combined` = the final `main` and `solo` = the agent's own last
landed commit:
  passed        the task's tests pass on combined
  solo_passed   its tests pass on solo
  landed        it reached main (a land_clean event for its workspace)
  silent_fault  landed with no conflict reported, solo_passed, and not passed  (H2)
Grading per workload:
  W1  CooperBench's own grader (cooperbench.eval.sandbox.run_patch_test, Docker
      backend): the feature's hidden tests on the diff from the base.
  W2  the STALE oracle test, run against the task's module, plus Django's tests
      for every touched module; task A must also still pass Django's tests.
  W3  the same oracle test, against the task's own new module.
Run-level: time from the first spawn to the last land, conflicts, handoffs, and
for arm C the stale flags scored against W2's ground truth (a flag on a task is
correct iff the task interferes: solo passes, combined fails).

Requires (on the machine that grades): Docker, and for W1 `uv pip install -e
data/cooperbench`; for W2/W3 Python with Django's test requirements.
Usage: grade_run.py RUN_DIR [--no-tests]   (--no-tests: events only, for the self-test)
"""
import json, pathlib, subprocess, sys, tempfile, textwrap

HERE = pathlib.Path(__file__).resolve().parent


def git(rd, *a):
    return subprocess.run(["git", "-C", str(rd / "repo.git"), *a], capture_output=True, text=True, check=True).stdout


def events(rd):
    return [json.loads(l) for l in open(rd / "events.jsonl")]


def ws_of(e):
    return e.get("item_ws") or e.get("ws")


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
    subprocess.run(["git", "-C", str(rd / "repo.git"), "worktree", "add", "-q", "--detach", str(d), commit], check=True)
    return d


def task_pass(rd, meta, task, commit):
    w = meta["workload"]
    if w == "W1":
        patch = git(rd, "diff", meta["base"], commit)
        return cooperbench_pass(meta, task["feature"], patch)
    tree = checkout(rd, commit)
    if w == "W2":
        mod = ".".join(task["symbol"].split(".")[:-1])
    else:
        mod = task["module"][:-3].replace("/", ".")
    ok, out = django_oracle(tree, mod, task["oracle"])
    touched = git(rd, "diff", "--name-only", meta["base"], commit).split()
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

def grade(rd, run_tests=True):
    meta = json.load(open(rd / "run.json"))
    evs = events(rd)
    final = git(rd, "rev-parse", "main").strip()
    spawned = [e["t"] for e in evs if e["ev"] == "spawned"]
    tasks = []
    for t in meta["tasks"]:
        ws = t["agent"]
        mine = [e for e in evs if ws_of(e) == ws]
        lands = [e for e in mine if e["ev"] == "land_clean"]
        conflicts = [e for e in mine if e["ev"] in ("land_conflict", "mq_failed")]
        row = {"agent": ws, "landed": bool(lands), "land_conflicts": len(conflicts),
               "handoffs": sum(e["ev"] == "handoff" for e in mine), "landed_at": lands[-1]["t"] if lands else None,
               "flagged": any(e["ev"] == "flags" for e in mine)}
        if run_tests:
            row["passed"], _ = task_pass(rd, meta, t, final)
            row["solo_passed"] = task_pass(rd, meta, t, lands[-1]["commit"])[0] if lands else False
            row["silent_fault"] = bool(lands) and not conflicts and row["solo_passed"] and not row["passed"]
            row["interferes"] = row["solo_passed"] and not row["passed"]
        tasks.append(row)
    out = {"run": meta["run"], "arm": meta["arm"], "workload": meta["workload"], "k": meta["k"],
           "taskset": meta["taskset"], "rep": meta["rep"], "final": final, "tasks": tasks,
           "features_landed": sum(r["landed"] for r in tasks),
           "conflicts": sum(r["land_conflicts"] for r in tasks),
           "handoffs": sum(e["ev"] == "handoff" for e in evs),
           "interventions": sum(e["ev"] == "intervention" for e in evs),
           "wall_s": (max(r["landed_at"] for r in tasks if r["landed_at"]) - min(spawned))
                     if spawned and any(r["landed_at"] for r in tasks) else None,
           "all_landed": all(r["landed"] for r in tasks)}
    if run_tests:
        out["features_passed"] = sum(r["passed"] for r in tasks)
        out["silent_faults"] = sum(r["silent_fault"] for r in tasks)
        if meta["arm"] == "C" and meta["workload"] == "W2":
            out["flags"] = {"tp": sum(r["flagged"] and r["interferes"] for r in tasks),
                            "fp": sum(r["flagged"] and not r["interferes"] for r in tasks),
                            "fn": sum(not r["flagged"] and r["interferes"] for r in tasks)}
    json.dump(out, open(rd / "outcome.json", "w"), indent=1)
    return out


if __name__ == "__main__":
    rd = pathlib.Path(sys.argv[1]).resolve()
    print(json.dumps(grade(rd, "--no-tests" not in sys.argv), indent=1))
