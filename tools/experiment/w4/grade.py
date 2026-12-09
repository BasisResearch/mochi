"""W4's grader (called by grade_run.py for workload W4; no model calls).

A run passes when, on the final `main`:
  build       `lake build` succeeds (against $E2ENV's prebuilt Mathlib)
  closed      no declaration's axioms include sorryAx (every obligation, and anything else, proved);
              per obligation, `closed` means its own proof does not mention sorryAx
  statements  every declaration of the original project is still there with the same elaborated
              statement hash, and every non-theorem with the same value hash (C17 facts: a weakened
              statement or a redefined term is caught even if it still elaborates)
  axioms      every declaration's axioms are within propext, Classical.choice, Quot.sound, and no
              `axiom` was added
The facts are `leanfacts dump` of a scratch Mochi store of the final tree, its cache seeded from the
task's store (so only the modules the agents changed are elaborated), one module per process.
Per obligation: closed on main or not. Per agent: clean landings, and (arm C) gate flags.
"""
import json, os, pathlib, shutil, subprocess, sys, tempfile, time

STD = {"propext", "Classical.choice", "Quot.sound"}


def lean_env():
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
    import prepare_run
    return prepare_run.E2ENV, prepare_run.w4_env()


def lfloop(lf, store, args, env, tries=400):
    """leanfacts STORE ARGS, rerun while it stops at its memory budget (exit 75)."""
    env = dict(env, LEANFACTS_BUDGET_MB="1")
    for _ in range(tries):
        r = subprocess.run([lf, str(store), *args], env=env, capture_output=True, text=True)
        if r.returncode != 75:
            return r
    raise SystemExit("grade w4: leanfacts never finished")


def facts_of(tree, task_dir, mochi, lf, env, work):
    store = work / "store"
    shutil.rmtree(store, ignore_errors=True)
    (store / "base").mkdir(parents=True)
    subprocess.run(["cp", "-a", f"{tree}/.", str(store / "base")], check=True)
    shutil.rmtree(store / "base" / ".lake", ignore_errors=True)
    shutil.rmtree(store / "base" / ".git", ignore_errors=True)
    subprocess.run([mochi, "init"], cwd=store, check=True, capture_output=True)
    subprocess.run([mochi, "snapshot", "base"], cwd=store, check=True, capture_output=True)
    shutil.rmtree(store / "base")
    shutil.copytree(task_dir / "store-src" / ".mochi" / "facts-cache", store / ".mochi" / "facts-cache")
    r = lfloop(lf, store, ["dump"], env)
    if r.returncode:
        return None, (r.stdout + r.stderr)[-3000:]
    return {d["name"]: d for d in map(json.loads, r.stdout.splitlines()) if d}, ""


def lake_build(tree, e2env):
    (tree / ".lake").mkdir(exist_ok=True)
    if not (tree / ".lake" / "packages").exists():
        (tree / ".lake" / "packages").symlink_to(e2env / "packages")
    env = dict(os.environ, PATH=f"{e2env / 'lean' / 'bin'}:{os.environ['PATH']}")
    t0 = time.time()
    r = subprocess.run(["lake", "build"], cwd=tree, env=env, capture_output=True, text=True)
    return r.returncode == 0, round(time.time() - t0, 1), (r.stdout + r.stderr)[-3000:]


def check(orig, final, obligations):
    changed = sorted(n for n, d in orig.items() if n not in final or final[n]["stmt"] != d["stmt"]
                     or (d["kind"] != "theorem" and final[n]["value"] != d["value"]))
    sorried = sorted(n for n, d in final.items() if d["sorry"])
    bad_ax = {n: sorted(set(d["axioms"]) - STD - {"sorryAx"}) for n, d in final.items()}
    bad_ax = {n: a for n, a in bad_ax.items() if a}
    new_axioms = sorted(n for n, d in final.items() if d["kind"] == "axiom" and n not in orig)
    # an obligation is closed when its own proof no longer mentions sorryAx; `sorry` in the facts is
    # transitive (the axiom closure), so a proof that uses an open obligation is closed but not clean
    closed = {o: (o in final and "sorryAx" not in final[o]["uses"]) for o in obligations}
    return {"statements_changed": changed, "sorried": sorried,
            "sorried_direct": sorted(n for n, d in final.items() if "sorryAx" in d["uses"]), "nonstandard_axioms": bad_ax,
            "new_axioms": new_axioms, "obligations_closed": closed,
            "closed": sum(closed.values()), "obligations": len(closed),
            "helpers_added": sorted(set(final) - set(orig))}


def grade_w4(rd, meta, evs, final_commit, checkout, run_tests=True):
    task_dir = pathlib.Path(meta["tests"]["task_dir"])
    task = json.load(open(task_dir / "task.json"))
    obligations = [o["name"] for o in task["obligations"]]
    agents = []
    for t in meta["tasks"]:
        mine = [e for e in evs if (e.get("item_ws") or e.get("ws") or e.get("workspace")) == t["agent"]]
        agents.append({"agent": t["agent"],
                       "lands": sum(e["event"] == "land" and not e.get("conflicts") for e in mine),
                       "land_conflicts": sum(e["event"] in ("conflict",) or (e["event"] == "land" and bool(e.get("conflicts")))
                                             for e in mine),
                       "gate_flags": sum(e["event"] == "flag" and e.get("flag") == "gate" for e in mine)
                                     + sum(e["event"] == "gate" and bool(e.get("flagged")) for e in mine),
                       "claims": sum(e["event"] in ("claim",) for e in mine),
                       "git_attempts": sum(e["event"] == "git_attempt" for e in mine),
                       "done": any(e["event"] == "agent_done" for e in mine)})
    out = {"run": meta["run"], "arm": meta["arm"], "workload": "W4", "k": meta["k"], "taskset": meta["taskset"],
           "rep": meta["rep"], "harness": meta.get("harness"), "final": final_commit,
           "final_conflicted": run_tests and final_commit is None, "agents": agents,
           "tasks": [{"agent": a["agent"], "landed": a["lands"] > 0, "land_conflicts": a["land_conflicts"]}
                     for a in agents],
           "features_landed": sum(a["lands"] > 0 for a in agents),
           "conflicts": sum(a["land_conflicts"] for a in agents),
           "handoffs": sum(e["event"] == "handoff" for e in evs),
           "interventions": sum(e["event"] == "intervention" for e in evs),
           "git_attempts": sum(e["event"] == "git_attempt" for e in evs),
           "gate_flags": sum(a["gate_flags"] for a in agents),
           "all_landed": all(a["lands"] > 0 for a in agents),
           "leakage": task.get("leakage"),
           # arm C: each landing's statement check apart from the rest. Before the PREREG amendment of
           # 2026-12-09 (fingerprints): leanfacts on main and the workspace (facts_*); after it: the harness's
           # build (build_s), the check inside `mochi land` (statement_check_s, how) and main's nodes (after_s)
           "land_timings": [{k: e.get(k) for k in ("ws", "lock_wait_s", "refresh_s", "facts_main_s", "facts_ws_s",
                                                    "facts_s", "build_s", "statement_check_s", "how",
                                                    "mochi_land_s", "after_s", "total_s")}
                            for e in evs if e["event"] == "w4_land_timing"]}
    spawned = [e["ts"] / 1000 for e in evs if e["event"] == "spawned"]
    landed = [e["ts"] / 1000 for e in evs if e["event"] in ("land", "resolve") and not e.get("conflicts")]
    out["wall_s"] = (max(landed) - min(spawned)) if spawned and landed else None
    if not run_tests or final_commit is None:
        out["passed"] = False
        return out
    e2env, env = lean_env()
    work = pathlib.Path(tempfile.mkdtemp(prefix="e2grade-"))
    tree = checkout(rd, final_commit)
    ok, secs, log = lake_build(tree, e2env)
    orig = {d["name"]: d for d in map(json.loads, open(task_dir / "facts-orig.jsonl"))}
    final, err = facts_of(tree, task_dir, meta["tools"].get("mochi") or str(e2env / "bin" / "mochi"),
                          str(e2env / "bin" / "leanfacts"), env, work)
    out["build"] = {"ok": ok, "secs": secs, "log": log if not ok else ""}
    if final is None:
        out["facts_error"] = err
        out["passed"] = False
        return out
    c = check(orig, final, obligations)
    out["w4"] = c
    out["features_passed"] = c["closed"]
    out["silent_faults"] = len(c["statements_changed"])   # W4's analogue: a weakened statement on main
    out["passed"] = (ok and not c["statements_changed"] and not c["sorried"] and not c["nonstandard_axioms"]
                     and not c["new_axioms"])
    shutil.rmtree(work, ignore_errors=True)
    return out
