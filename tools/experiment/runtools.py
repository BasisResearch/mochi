#!/usr/bin/env python3
"""A run's tools, installed as <run>/bin/<tool>. Every call appends to
<run>/events.jsonl, which grade_run.py and the site (tools/site/build_experiment.py) read.

  land [--status]   land the current workspace's change on main (per arm, from run.json)
  handoff WHAT      write a ticket for the resolver
  mq                arm B's merge queue: run it in the background for the whole run
  conflicts         arm C: `mochi conflicts`
  resolve ID...     arm C: `mochi resolve ID... --workspace <this workspace>`
  refresh           arm C: `mochi refresh <this workspace>`: move it onto the current main, keeping its
                    edits (refused if they conflict with main, or main changed a file it read since its
                    last landing: land first). PREREG amendment 2026-12-07
  fresh NAME        arm C: a new workspace NAME on the current main (`mochi workspace new NAME --base
                    head`), the place to resolve: a conflicted file is written as one side, every
                    side is in NAME/.mochi/conflicts/PATH.CHANGE
  obligations       arm C on W4: `mochi obligations` (C14 P6: the open sorry obligations, with holders)
  claim NAME        arm C on W4: `mochi claim NAME --workspace <this workspace>`; release NAME likewise
  capture           arm C on Linux: the fanotify read capture on <run>/mochi, into <run>/reads.log,
                    until <run>/finished exists (start it before any agent)
  agent ROLE        start ROLE's agent in its workspace: opencode on the local model, or claude
                    (run.json "harness"); arm C puts <run>/nogit first on its PATH
  done              an agent's own "my change is on main": logs agent_done and writes <run>/done/<ws>
                    (the claude harness's completion marker; claude_driver.py reads it)
  status STATE      set run.json's status (prepared, running, finished, graded)
  event NAME [k=v]  the lead's own events (spawned, done, killed, finished); `spawned` also sets
                    status running (the claude harness's SessionStart hook logs it)

Events are JSON lines with `ts` (ms since the epoch), `event` and `ws` (the workspace):
land (landed on main; `conflicts`: the conflicts recorded with it, arm D), conflict
(arms A, B: the land stopped on a conflict; arm D: recorded with the land),
land_refused, handoff, mq_enqueued, mq_merged, mq_failed, git_attempt (arm C), and
the lead's events. In arm C, `mochi` writes land, flag, conflict and resolve itself,
to <run>/mochi/.mochi/events.jsonl (with `workspace` for `ws`).
"""
import json, os, pathlib, re, signal, subprocess, sys, time


def run_dir():
    if os.environ.get("E1_RUN"):
        return pathlib.Path(os.environ["E1_RUN"])
    p = pathlib.Path.cwd().resolve()
    for d in [p] + list(p.parents):
        if (d / "run.json").exists():
            return d
    raise SystemExit("not inside a run directory")


RD = None


def log(ev, **kw):
    kw.setdefault("ws", pathlib.Path.cwd().name)
    with open(RD / "events.jsonl", "a") as f:
        f.write(json.dumps(dict(ts=int(time.time() * 1000), event=ev, **kw)) + "\n")


def meta():
    return json.load(open(RD / "run.json"))


def set_status(state):
    m = meta()
    m["status"] = state
    tmp = RD / "run.json.tmp"
    json.dump(m, open(tmp, "w"), indent=1)
    st = (RD / "run.json").stat()
    if os.geteuid() == 0:     # root (the lead's `finish`) keeps the run's owner, so grading as evals can write it
        os.chown(tmp, st.st_uid, st.st_gid)
    os.replace(tmp, RD / "run.json")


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
            log("conflict", main=old, out=(r.stdout + r.stderr)[-2000:])
            sys.exit("land: rebasing onto main conflicts (your branch is unchanged).\n" + (r.stdout + r.stderr)[-2000:])
        head = git("rev-parse", "HEAD").stdout.strip()
        if ff_main(head, old):
            log("land", commit=head, main_before=old, conflicts=[])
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
        mine = [e for e in evs if e.get("item_ws") == ws or (e.get("ws") == ws and e["event"].startswith("mq_"))]
        print(json.dumps(mine[-1] if mine else {"event": "none"}))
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
    m = meta()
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
                log("conflict", item_ws=it["ws"])
                ticket(it["ws"], "merge queue: rebase onto main conflicts")
            else:
                ok, out = run_tests(m, scratch)
                head = git("rev-parse", "HEAD").stdout.strip()
                if ok and ff_main(head, old):
                    log("mq_merged", item_ws=it["ws"], commit=head, main_before=old)
                    log("land", item_ws=it["ws"], commit=head, main_before=old, conflicts=[])
                else:
                    log("mq_failed", item_ws=it["ws"], why="tests" if not ok else "main moved", out=out[-2000:])
                    ticket(it["ws"], "merge queue: tests failed after rebase" if not ok else "merge queue: main moved")
            done += 1
        time.sleep(2)


def run_tests(meta, tree):
    """The queue's test command: the run's grader restricted to what is cheap per merge."""
    import grade_run
    return grade_run.quick_tests(meta, pathlib.Path(tree))


# --- arm C: Mochi (C13) -------------------------------------------------------------

def mochi(*args, env_extra=None, after=None):
    """Run `mochi ARGS --json` in the run's Mochi repository for this workspace; print its JSON,
    exit with its code. The read set comes from the capture (Linux) via MOCHI_READS_LOG."""
    m = meta()
    ws = pathlib.Path.cwd().resolve()
    root = (RD / "mochi").resolve()
    if ws.parent != root / "ws" and args[0] not in ("conflicts", "workspace"):
        sys.exit(f"run this from your workspace (under {root / 'ws'})")
    env = dict(os.environ)
    if m["tools"].get("mochi_reads"):
        pid = (RD / "capture.pid").read_text().strip() if (RD / "capture.pid").exists() else ""
        try:   # the capture runs as root and the agent may not: EPERM still means it is alive
            os.kill(int(pid), 0)
        except PermissionError:
            pass
        except (ValueError, OSError):
            log("land_refused", why="read capture not running")
            sys.exit("the run's read capture is not running (the lead starts ../bin/capture); tell the lead")
        env["MOCHI_READS_LOG"] = str(RD / "reads.log")
    env.update(env_extra or {})
    r = subprocess.run([m["tools"]["mochi"], *[a.replace("{ws}", ws.name) for a in args], "--json"],
                       cwd=root, capture_output=True, text=True, env=env)
    try:
        json.loads(r.stdout)
    except Exception:
        log("land_refused", why=f"mochi {args[0]} failed", out=(r.stdout + r.stderr)[-2000:])
    if after:
        after(r)
    sys.stdout.write(r.stdout)
    sys.stderr.write(r.stderr)
    sys.exit(r.returncode)


E2ENV = pathlib.Path(os.environ.get("E2ENV", "/opt/e2-env"))


def w4_build(m, env, name, src):
    """The harness's own Lake build of SRC's files in RD/hbuild/NAME (E2's statement check reads only
    these .olean files, never the agent's, which could be stale or doctored: PREREG amendment 2026-12-09).
    A workspace's build starts as a copy of main's, so Lake rebuilds only what its inputs' hashes say changed.
    True when the build succeeded."""
    import shutil
    hb = RD / "hbuild"
    d = hb / name
    if not d.exists():
        hb.mkdir(exist_ok=True)
        if name != "main" and (hb / "main" / ".lake").exists():
            shutil.copytree(hb / "main", d, symlinks=True)
        else:
            d.mkdir()
    if src is not None:
        subprocess.run(["rsync", "-a", "--delete", "--exclude", ".lake", "--exclude", ".mochi", f"{src}/", f"{d}/"],
                       check=True)
    pk = d / ".lake" / "packages"
    if not pk.is_symlink():
        (d / ".lake").mkdir(exist_ok=True)
        pk.symlink_to(E2ENV / "packages")
    r = subprocess.run([m["tools"]["lake"], "build"], cwd=d, env=env, capture_output=True, text=True)
    if r.returncode:
        log("w4_build_failed", name=name, out=(r.stdout + r.stderr)[-1500:])
    return r.returncode == 0


def w4_main(m, env):
    """main's nodes and facts from the harness's build of main's Lean files (`leanfacts export-lean`,
    `lake build`, `leanfacts nodes-main`): after a landing whose workspace cannot be promoted."""
    store = str(RD / "mochi")
    t0 = time.time()
    (RD / "hbuild" / "main").mkdir(parents=True, exist_ok=True)
    r = subprocess.run([m["tools"]["leanfacts"], store, "export-lean", str(RD / "hbuild" / "main")], env=env,
                       capture_output=True, text=True)
    ok = r.returncode == 0 and w4_build(m, env, "main", None)
    if ok:
        r = subprocess.run([m["tools"]["leanfacts"], store, "nodes-main", str(RD / "hbuild" / "main")], env=env,
                           capture_output=True, text=True)
        ok = r.returncode == 0
    log("w4_main", ok=ok, secs=round(time.time() - t0, 1), out=(r.stdout + r.stderr)[-500:])


def land_w4c():
    """Arm C on W4: `mochi land` runs the statement check itself (MOCHI_LEANFACTS): `leanfacts statements`,
    the pinned statements' fingerprints and the workspace's facts from the harness's own build of the
    workspace (`w4_build`), and `leanfacts write-all` (elaborating) when that cannot say. Under one lock per
    run (the store's facts and nodes are shared). After a clean landing the workspace's nodes and facts
    become main's (`leanfacts promote`); after any other landing they are made from a build of main."""
    import fcntl
    m = meta()
    ws = pathlib.Path.cwd().resolve().name
    import prepare_run
    env = dict(os.environ, **prepare_run.w4_env())
    env["PATH"] = str(E2ENV / "lean" / "bin") + ":" + env.get("PATH", "")
    m["tools"].setdefault("lake", str(E2ENV / "lean" / "bin" / "lake"))
    tm, t = {}, time.time()
    lock = open(RD / "facts.lock", "a")
    fcntl.flock(lock, fcntl.LOCK_EX)
    tm["lock_wait_s"] = round(time.time() - t, 1)
    print("land: building this workspace and checking the pinned statements (seconds)...", file=sys.stderr,
          flush=True)
    # first move the workspace onto main when Mochi allows it (as arm A's land rebases): the landing then
    # merges nothing and the gate's verdict is exact, not computed from a stale workspace (PREREG
    # amendment 2026-12-09, D10)
    t = time.time()
    r = subprocess.run([m["tools"]["mochi"], "refresh", ws, "--json"], cwd=RD / "mochi", capture_output=True, text=True)
    tm["refresh_s"] = round(time.time() - t, 1)
    log("w4_refresh", ok=r.returncode == 0, out=(r.stdout + r.stderr)[-500:])
    t0 = time.time()
    built = w4_build(m, env, ws, RD / "mochi" / "ws" / ws)
    tm["build_s"] = round(time.time() - t0, 1)
    log("w4_build", ws=ws, ok=built, secs=tm["build_s"])
    lf_env = dict(prepare_run.w4_env(), MOCHI_LEANFACTS=m["tools"]["leanfacts"], MOCHI_LEAN_BUILDS=str(RD / "hbuild"))
    new_mochi = b"MOCHI_LEANFACTS" in pathlib.Path(m["tools"]["mochi"]).read_bytes()
    if not new_mochi:
        # a mochi from before change 122 does not run the statement check: write the facts here, as before,
        # or its gate would not run at all
        log("w4_old_mochi", mochi=m["tools"]["mochi"])
        r = subprocess.run([m["tools"]["leanfacts"], str(RD / "mochi"), "write-all", ws], env=env, capture_output=True,
                           text=True)
        if r.returncode:
            log("facts_failed", args=["write-all", ws], out=(r.stdout + r.stderr)[-2000:])
        tm["facts_s"] = round(time.time() - t0 - tm["build_s"], 1)
        log("facts_written", secs=tm["facts_s"], how="write-all")

    def maintain(rep):
        # main's nodes and facts for the next landing: the workspace's after a clean landing, else rebuilt
        if not new_mochi or "change" not in rep:
            return
        t1 = time.time()
        if rep.get("flags") == ["clean"]:
            p = subprocess.run([m["tools"]["leanfacts"], str(RD / "mochi"), "promote", ws], env=env,
                               capture_output=True, text=True)
            log("w4_promote", ws=ws, ok=p.returncode == 0, secs=round(time.time() - t1, 2))
            if p.returncode == 0:
                return
        w4_main(m, env)

    def after(r):
        # the statement check's share of a landing, apart from the rest (Kiran wants landings fast, D10;
        # PREREG amendments 2026-12-09): lock wait, refresh, the harness's build, `mochi land` with the
        # check inside it (statement_check_s, how), then main's nodes for the next landing (after_s)
        tm["mochi_land_s"] = round(time.time() - t_land, 1)
        for line in r.stderr.splitlines():
            mm = re.match(r"mochi: statement check \((fingerprints|elaborated)\): (\d+) ms", line)
            if mm:
                tm["how"], tm["statement_check_s"] = mm.group(1), round(int(mm.group(2)) / 1000, 2)
                log("statement_check", ws=ws, how=mm.group(1), ms=int(mm.group(2)))
        t1 = time.time()
        try:
            maintain(json.loads(r.stdout))
        except Exception:
            pass
        tm["after_s"] = round(time.time() - t1, 1)
        tm["total_s"] = round(sum(v for k, v in tm.items() if k.endswith("_s") and k != "statement_check_s"), 1)
        log("w4_land_timing", **tm)

    t_land = time.time()
    mochi("land", "{ws}", env_extra=lf_env, after=after)     # exits; the lock goes with the process


def capture():
    m = meta()
    with open(RD / "reads.log", "a") as out:
        p = subprocess.Popen([m["tools"]["mochi_reads"], str((RD / "mochi").resolve())], stdout=out)
    (RD / "capture.pid").write_text(str(p.pid))
    log("capture_started", ws="", pid=p.pid)
    while not (RD / "finished").exists() and p.poll() is None:
        time.sleep(2)
    if p.poll() is None:
        p.send_signal(signal.SIGTERM)
    log("capture_stopped", ws="", code=p.wait())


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
    if st[0] == "conflict":
        log("conflict", commit=st[1])
    log("land", commit=st[1], conflicts=["recorded"] if st[0] == "conflict" else [])
    print("land: main is now", st[1][:12], "(with a recorded conflict)" if st[0] == "conflict" else "")


# --- shared ------------------------------------------------------------------------

def ticket(ws, what):
    q = RD / "queue"
    n = len(list(q.glob("*.json"))) + len(list((q / "done").glob("*.json")))
    p = q / f"t{n:03d}-{ws}.json"
    p.write_text(json.dumps({"workspace": ws, "what": what, "t": time.time()}))
    log("handoff", item_ws=ws, ticket=p.name, what=what)
    return p


OC_USER, OC = "e1oc", pathlib.Path("/opt/e1oc")


def as_agents_user(role):
    """Root only: start this command again as the isolated user (PREREG amendment 2026-12-18), before anything
    touches the run directory, which the agents can write. In the fleet slice, so production wins under load;
    with a clean environment, and no way back to more rights (no_new_privs)."""
    me = str(OC / "harness" / "runtools.py")
    unit = re.sub(r"[^A-Za-z0-9_-]", "-", f"{RD.name}-{role}-{os.getpid()}")
    os.execvp("fleet-run", ["fleet-run", "--name", unit, "setpriv", "--reuid", OC_USER, "--regid", OC_USER,
                            "--init-groups", "--no-new-privs", "--inh-caps=-all", "--bounding-set=-all",
                            "env", "-i", f"PATH={OC / 'bin'}:/usr/bin:/bin", f"USER={OC_USER}", "LANG=C.UTF-8",
                            f"TERM={os.environ.get('TERM', 'xterm-256color')}", f"E1_RUN={RD}",
                            "/usr/bin/python3", me, "agent", role])


def oc_env(m, role):
    """The agent's environment. Everything it writes outside its workspace stays in the run (home, caches,
    temporary files), so nothing carries over to a later run. The rest is as in the claude harness
    (prepare_run.launch_cmd): the task's test env on PATH, TZ=UTC, no bytecode or pytest cache files."""
    d = RD / ".opencode" / role          # also its sessions, and so its token counts
    for x in ("home", "cache/opencode", "state", "tmp"):
        (d / x).mkdir(parents=True, exist_ok=True)
    seed = OC / "cache-seed" / "models.json"
    if seed.exists():
        (d / "cache" / "opencode" / "models.json").write_bytes(seed.read_bytes())
    env = dict(os.environ, HOME=str(d / "home"), XDG_DATA_HOME=str(d), XDG_CACHE_HOME=str(d / "cache"),
               XDG_STATE_HOME=str(d / "state"), XDG_CONFIG_HOME=str(OC / "etc"), TMPDIR=str(d / "tmp"),
               GIT_CONFIG_GLOBAL=str(OC / "etc" / "gitconfig"), PYTHONDONTWRITEBYTECODE="1", TZ="UTC",
               PYTEST_ADDOPTS="-p no:cacheprovider", OPENCODE_DISABLE_AUTOUPDATE="1",
               OPENCODE_DISABLE_MODELS_FETCH="1", OPENCODE_DISABLE_LSP_DOWNLOAD="1")
    if m.get("env"):
        env.update(VIRTUAL_ENV=m["env"], PATH=f"{m['env']}/bin:{env['PATH']}")
    return env


def opencode_argv(rd, m, prompt):
    args = ["--auto", "--prompt", prompt]
    if m.get("opencode_run_model"):
        args = ["run", "--format", "json", "--model", m["opencode_run_model"], prompt]
    if m.get("coordinate") and m["arm"] == "C":
        launcher = rd / "bin/agent-tools/opencode/coordinate.py"
        return [sys.executable, str(launcher), m["tools"]["mochi"], *args]
    return ["opencode", *args]


def agent(role):
    """Become ROLE's agent, in its workspace, with the run's harness."""
    if not re.fullmatch(r"a\d+|resolver", role):
        sys.exit(f"agent: no role {role}")
    m = meta()
    if m.get("harness", "opencode") == "opencode" and os.geteuid() == 0:
        as_agents_user(role)
    if role not in m["workspaces"] or role == "taskA":
        sys.exit(f"agent: no role {role} (one of {', '.join(r for r in m['workspaces'] if r != 'taskA')})")
    prompt = (RD / "prompts" / f"{role}.md").read_text()
    env = oc_env(m, role) if m.get("harness", "opencode") == "opencode" else dict(os.environ)
    if m["arm"] == "C":
        env["PATH"] = f"{RD / 'nogit'}:{env.get('PATH', '/usr/bin:/bin')}"
    os.chdir(m["workspaces"][role])
    if m.get("harness", "opencode") == "opencode":
        argv = opencode_argv(RD, m, prompt)
    else:
        # the claude harness: the lead spawns m["launch"][role] in a Cove termling instead (claude_driver.md);
        # this is the same command, for a terminal by hand
        os.execvp("bash", ["bash", "-lc", m["launch"][role]])
    log("spawned", ws=role, agent=role, harness="opencode")
    if m["status"] == "prepared":
        set_status("running")
    os.execvpe(argv[0], argv, env)


def main():
    global RD
    RD = run_dir()
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    cmd, args = sys.argv[1], sys.argv[2:]
    arm = meta()["arm"]
    w4 = meta().get("workload") == "W4"
    if cmd == "land":
        {"A": land_git, "B": lambda: land_mq("--status" in args),
         "C": land_w4c if w4 else lambda: mochi("land", "{ws}"), "D": land_jj}[arm]()
    elif cmd in ("obligations", "claim", "release"):
        if not (arm == "C" and w4):
            sys.exit(f"{cmd}: arm C on W4 only")
        if cmd == "obligations":
            mochi("obligations")
        elif len(args) != 1:
            sys.exit(f"usage: ../bin/{cmd} NAME   (names from ../bin/obligations)")
        else:
            ob = args[0]
            if "@" not in ob:     # a declaration name: the obligation id is NAME@<statement hash>
                r = subprocess.run([meta()["tools"]["mochi"], "obligations", "--json"], cwd=RD / "mochi",
                                   capture_output=True, text=True)
                ids = [o.get("id") or o.get("obligation") or o.get("key")
                       for o in (json.loads(r.stdout or "{}").get("obligations") or [])]
                ids = [i for i in ids if i and i.split("@")[0] == ob]
                ob = ids[0] if len(ids) == 1 else ob
            mochi(cmd, ob, "--workspace", "{ws}")
    elif cmd in ("conflicts", "resolve", "capture", "fresh", "refresh"):
        if arm != "C":
            sys.exit(f"{cmd}: arm C only")
        if cmd == "conflicts":
            mochi("conflicts")
        elif cmd == "resolve":
            if not args:
                sys.exit("usage: ../bin/resolve ID...   (ids from ../bin/conflicts)")
            mochi("resolve", *args, "--workspace", "{ws}")
        elif cmd == "refresh":
            mochi("refresh", "{ws}")
        elif cmd == "fresh":
            if len(args) != 1:
                sys.exit("usage: ../bin/fresh NAME   (then cd ../NAME)")
            mochi("workspace", "new", args[0], "--base", "head")
        else:
            capture()
    elif cmd == "agent":
        agent(args[0] if args else "")
    elif cmd == "status":
        set_status(args[0])
    elif cmd == "handoff":
        print("handoff:", ticket(pathlib.Path.cwd().name, " ".join(args) or "conflict").name)
    elif cmd == "mq":
        mq()
    elif cmd == "done":
        ws = pathlib.Path.cwd().name
        (RD / "done").mkdir(exist_ok=True)
        (RD / "done" / ws).write_text(str(time.time()))
        log("agent_done", agent=ws)
        print("done: recorded; now say DONE")
    elif cmd == "event":
        log(args[0], **dict(a.split("=", 1) for a in args[1:]))
        if args[0] == "finished":
            set_status("finished")
        elif args[0] == "spawned" and meta()["status"] == "prepared":
            set_status("running")
    else:
        sys.exit(f"unknown tool {cmd}")


if __name__ == "__main__":
    main()
