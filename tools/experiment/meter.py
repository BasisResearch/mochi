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

Each run's tokens.total also gets "weighted": its tokens in first-pair-equivalent units, each class
(input, output, cache write, cache read) times its published price on the run's model (run.json
"model") over the same class's price on REF_MODEL, the model the cap was calibrated on (PRICES).

--status FILE (the box: /root/e1-status.json) sets budget.used_pct from weighted tokens: their sum
over every metered run under the runs' root(s) (dry runs excluded) as a share of BUDGET_TOKENS = 15%,
with budget.tokens (weighted), budget.raw_tokens, budget.measured and a note. The weekly % stays in each run.json "usage" for
reference only: it is account-wide.
"""
import json, os, pathlib, pwd, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
TRACKER = HERE.parent.parent / "coord" / "tracker.py"


def projects_of(meta):
    owner, profile = meta.get("owner"), meta.get("profile") or "second"
    home = pathlib.Path(pwd.getpwnam(owner).pw_dir) if owner else pathlib.Path.home()
    p = home / ".local/share/vibux/agent-profiles/claude" / profile / "projects"
    return p if p.exists() else pathlib.Path.home() / ".claude" / "projects"


ARCHIVE = pathlib.Path(os.environ.get("EVAL_TRANSCRIPTS", "/root/eval-transcripts"))   # archive_transcripts.py


def tokens_by_run(projects):
    """Tokens per run from a profile's transcripts: the live projects folder and, when readable, its mirror in
    the archive that finished runs' transcripts move to (E2-iso-transcripts). A run is in one or the other."""
    res = {}
    for pj in (pathlib.Path(projects), ARCHIVE / pathlib.Path(projects).resolve().relative_to("/")):
        try:
            if not pj.is_dir():
                continue
        except PermissionError:
            continue
        with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as f:
            out = f.name
        subprocess.run([sys.executable, str(TRACKER), "runs", "--projects", str(pj), "--out", out], check=True)
        for run, t in json.load(open(out)).items():
            if run not in res or t.get("messages", 0) > res[run].get("messages", 0):
                res[run] = t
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


# Published per-token prices, USD per MTok (platform.claude.com/docs/en/about-claude/pricing, read
# 2026-12-07): base input, 5m cache write (1h writes are 2x input on both, the same ratio), cache read,
# output. The cap was calibrated on the pilot's first pair, which ran on REF_MODEL.
REF_MODEL = "claude-opus-5-5"
PRICES = {
    "claude-opus-5-5": {"input_tokens": 4.0, "cache_creation_input_tokens": 5.0,
                        "cache_read_input_tokens": 0.20, "output_tokens": 20.0},
    "claude-haiku-4-5-20251001": {"input_tokens": 1.0, "cache_creation_input_tokens": 1.25,
                                  "cache_read_input_tokens": 0.10, "output_tokens": 5.0},
}
PRICES["claude-haiku-4-5"] = PRICES["claude-haiku-4-5-20251001"]


def ratios(model):
    m = PRICES.get(model or REF_MODEL)
    if m is None:
        raise SystemExit(f"meter: no published prices recorded for model {model!r}; add them to PRICES")
    return {k: m[k] / PRICES[REF_MODEL][k] for k in m}


def weighted(total, model):
    r = ratios(model)
    return round(sum((total.get(k) or 0) * w for k, w in r.items()))


def meter(rds, projects=None):
    cache, out = {}, {}
    for rd in rds:
        meta = json.load(open(rd / "run.json"))
        pj = pathlib.Path(projects) if projects else projects_of(meta)
        if pj not in cache:
            cache[pj] = tokens_by_run(pj)
        t = cache[pj].get(meta["run"], {"total": {}, "roles": {}, "by_cat": {}, "messages": 0})
        t["metered_at"] = time.time()
        if t.get("total"):
            t["total"]["weighted"] = weighted(t["total"], meta.get("model"))
            t["total"]["weight_model"], t["total"]["weight_ref"] = meta.get("model") or REF_MODEL, REF_MODEL
        meta = json.load(open(rd / "run.json"))       # re-read: an agent may have set the status meanwhile
        meta["tokens"], meta["usage"] = t, usage(rd)
        write_json(rd / "run.json", meta)
        out[meta["run"]] = {"tokens": t.get("total"), "usage": meta["usage"]}
    return out


BUDGET_TOKENS = 8_500_000   # Kiran's calibration (2026-12-07): 15% of the weekly maximum ~ 8.5M REF_MODEL
CAP_PCT = 15                # eval tokens (the pilot's first two runs: 6.25M tokens while the account meter,
                            # which also counts other agents on the account, rose 11 points)


CAP_TOKENS = 22_670_000     # Kiran, 2026-12-08: 40% of the weekly maximum on the calibration above
                            # (8.5M = 15%); before that 19.83M (35%), 12.57M and first 8.5M. used_pct keeps
                            # the calibration, so cap_pct = CAP_TOKENS / BUDGET_TOKENS * CAP_PCT = 40%


def update_status(status_path, roots, profile="second"):
    """budget.used_pct: weighted tokens (all roles; input + output + cache read + cache write, each class
    priced against REF_MODEL) summed over every run under these roots that spent tokens, dry runs
    included (board D8: they come out of the same weekly allowance), as a share of the 15% cap's
    BUDGET_TOKENS. Tokens come from the transcripts, read-only, so a run nobody metered still counts.
    Only runs on `profile` count: each account has its own weekly allowance (E2's pair runs on another)."""
    used, raw, n, seen, models, cache = 0, 0, 0, set(), set(), {}
    for root in roots:
        for rj in root.glob("*/run.json"):
            try:
                m = json.load(open(rj))
            except Exception:
                continue
            if (m.get("profile") or "second") != profile:
                continue
            pj = projects_of(m)
            if pj not in cache:
                cache[pj] = tokens_by_run(pj)
            tot = (cache[pj].get(m.get("run"), {}).get("total") or {})
            if m.get("run") in seen or not tot.get("all"):
                continue
            seen.add(m.get("run"))
            used += weighted(tot, m.get("model"))
            raw += tot["all"]
            models.add(m.get("model") or REF_MODEL)
            n += 1
    p = pathlib.Path(status_path)
    st = json.loads(p.read_text()) if p.exists() else {}
    b = st.setdefault("budget", {})
    b["cap_pct"] = round(CAP_TOKENS / BUDGET_TOKENS * CAP_PCT, 2)
    b["used_pct"] = round(used / BUDGET_TOKENS * CAP_PCT, 2)
    b["tokens"], b["raw_tokens"], b["budget_tokens"] = used, raw, CAP_TOKENS
    b["measured"] = time.strftime("%Y-%m-%d %H:%M")
    rs = []
    for mo in sorted(models - {REF_MODEL}):
        r = ratios(mo)
        rs.append(f"{mo}: input {r['input_tokens']:g}x, output {r['output_tokens']:g}x, cache write "
                  f"{r['cache_creation_input_tokens']:g}x, cache read {r['cache_read_input_tokens']:g}x")
    b["note"] = (f"{used / 1e6:.2f}M of the {CAP_TOKENS / 1e6:.2f}M cap (Kiran, 2026-12-08: 40%; first 8.5M, then 12.57M, 19.83M) in "
                 f"first-pair-equivalent tokens over {n} runs, dry runs included "
                 f"({raw / 1e6:.2f}M raw; all roles; input + output + cache read + cache write, from the "
                 f"transcripts, one count per message), scaled so {BUDGET_TOKENS / 1e6:.1f}M = {CAP_PCT}%. "
                 f"Each token class counts at its published price on the run's model over its price on "
                 f"{REF_MODEL}, the first pair's model the cap was calibrated on"
                 + (f" ({'; '.join(rs)})" if rs else "")
                 + ". Source: platform.claude.com/docs/en/about-claude/pricing (read 2026-12-07).")
    for k in ("week_pct",):
        b.pop(k, None)
    write_json(p, st)
    return b


if __name__ == "__main__":
    args = sys.argv[1:]
    opt = lambda k: args[args.index(k) + 1] if k in args else None
    projects, status, profile = opt("--projects"), opt("--status"), opt("--profile") or "second"
    rds = [pathlib.Path(a).resolve() for i, a in enumerate(args)
           if not a.startswith("--") and (i == 0 or args[i - 1] not in ("--projects", "--status", "--profile"))]
    if not rds:
        sys.exit(__doc__)
    res = meter(rds, projects)
    if status:
        res["budget"] = update_status(status, sorted({rd.parent for rd in rds}), profile)
    print(json.dumps(res, indent=1))
