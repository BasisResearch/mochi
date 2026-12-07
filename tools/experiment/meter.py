#!/usr/bin/env python3
"""Meter the claude harness's runs (no model calls): tokens from the agents' Claude transcripts and
the account's weekly usage from the status line, into each run's run.json, and the running total
into the lead's status file for the experiment page.

  meter.py RUN_DIR... [--projects DIR] [--status FILE]

Per run, run.json gets
  "tokens": {"total": {input_tokens, output_tokens, cache_creation_input_tokens,
                       cache_read_input_tokens, all}, "roles": {aN|resolver: {...}},
             "by_cat": {implement|merge|vcs: {messages, ...}}, "messages", "metered_at"}
    from `coord/tracker.py runs` (deduplicated per message id, the maximum of each field;
    subagents' transcripts included), over the transcripts of the run's profile:
    ~<owner>/.local/share/vibux/agent-profiles/claude/<profile>/projects (run.json owner, profile).
  "usage": {"week_start_pct", "week_end_pct", "week_delta_pct", "resets_at", "cost_usd", "rows"}
    from <run>/usage.jsonl, which the status line (guard/e1_hook.py status) appends: the
    account's 7-day used_percentage (the /usage "current week" figure) when the run's first and
    last agent turns drew it, and the sum over sessions of Claude Code's own cost estimate.
    week_delta_pct is an upper bound on the run's share: everything else on the same account
    in that window counts too. None when the weekly window reset during the run.

--status FILE (the box: /root/e1-status.json) sets budget.used_pct to the sum of week_delta_pct
over every metered run under the runs' root(s), with budget.measured and a note.
"""
import json, os, pathlib, pwd, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
TRACKER = HERE.parent.parent / "coord" / "tracker.py"


def projects_of(meta):
    owner, profile = meta.get("owner"), meta.get("profile") or "second"
    home = pathlib.Path(pwd.getpwnam(owner).pw_dir) if owner else pathlib.Path.home()
    p = home / ".local/share/vibux/agent-profiles/claude" / profile / "projects"
    return p if p.exists() else pathlib.Path.home() / ".claude" / "projects"


def tokens_by_run(projects):
    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as f:
        out = f.name
    subprocess.run([sys.executable, str(TRACKER), "runs", "--projects", str(projects), "--out", out], check=True)
    res = json.load(open(out))
    os.unlink(out)
    return res


def usage(rd):
    rows = []
    p = rd / "usage.jsonl"
    if p.exists():
        for line in p.read_text(errors="ignore").splitlines():
            try:
                rows.append(json.loads(line))
            except Exception:
                pass
    wk = [r for r in rows if isinstance(r.get("seven_day"), (int, float))]
    cost = {}
    for r in rows:
        if isinstance(r.get("cost_usd"), (int, float)):
            cost[r.get("session")] = max(cost.get(r.get("session"), 0), r["cost_usd"])
    u = {"rows": len(rows), "cost_usd": round(sum(cost.values()), 4) if cost else None,
         "week_start_pct": None, "week_end_pct": None, "week_delta_pct": None, "resets_at": None}
    if wk:
        a, b = wk[0], wk[-1]
        u.update(week_start_pct=a["seven_day"], week_end_pct=b["seven_day"], resets_at=b.get("seven_day_resets"))
        if a.get("seven_day_resets") == b.get("seven_day_resets"):
            u["week_delta_pct"] = round(b["seven_day"] - a["seven_day"], 2)
    return u


def write_json(p, d):
    tmp = p.with_name(p.name + ".meter")
    tmp.write_text(json.dumps(d, indent=1))
    try:
        st = p.stat()
        if os.geteuid() == 0:
            os.chown(tmp, st.st_uid, st.st_gid)
    except FileNotFoundError:
        pass
    os.replace(tmp, p)


def meter(rds, projects=None):
    cache, out = {}, {}
    for rd in rds:
        meta = json.load(open(rd / "run.json"))
        pj = pathlib.Path(projects) if projects else projects_of(meta)
        if pj not in cache:
            cache[pj] = tokens_by_run(pj)
        t = cache[pj].get(meta["run"], {"total": {}, "roles": {}, "by_cat": {}, "messages": 0})
        t["metered_at"] = time.time()
        meta = json.load(open(rd / "run.json"))       # re-read: an agent may have set the status meanwhile
        meta["tokens"], meta["usage"] = t, usage(rd)
        write_json(rd / "run.json", meta)
        out[meta["run"]] = {"tokens": t.get("total"), "usage": meta["usage"]}
    return out


def update_status(status_path, roots):
    """budget.used_pct: the sum of week_delta_pct over every metered run under these roots."""
    used, n = 0.0, 0
    seen = set()
    for root in roots:
        for rj in root.glob("*/run.json"):
            try:
                m = json.load(open(rj))
            except Exception:
                continue
            d = (m.get("usage") or {}).get("week_delta_pct")
            if m.get("run") in seen or d is None:
                continue
            seen.add(m.get("run"))
            used += d
            n += 1
    p = pathlib.Path(status_path)
    st = json.loads(p.read_text()) if p.exists() else {}
    b = st.setdefault("budget", {"cap_pct": 15})
    b["used_pct"] = round(used, 2)
    b["measured"] = time.strftime("%Y-%m-%d %H:%M")
    b["note"] = (f"Sum over {n} metered runs of the account's weekly usage gained during each run "
                 "(an upper bound: other use of the account in those windows counts too).")
    write_json(p, st)
    return b


if __name__ == "__main__":
    args = sys.argv[1:]
    opt = lambda k: args[args.index(k) + 1] if k in args else None
    projects, status = opt("--projects"), opt("--status")
    rds = [pathlib.Path(a).resolve() for i, a in enumerate(args)
           if not a.startswith("--") and (i == 0 or args[i - 1] not in ("--projects", "--status"))]
    if not rds:
        sys.exit(__doc__)
    res = meter(rds, projects)
    if status:
        res["budget"] = update_status(status, sorted({rd.parent for rd in rds}))
    print(json.dumps(res, indent=1))
