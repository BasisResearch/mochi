#!/usr/bin/env python3
"""E1's preregistered analysis (PREREG.md). No model calls; standard library only.

Input: every <run>/outcome.json under the run roots, and `coord/tracker.py runs`
output for the tokens. Output: report.json and report.md.

Usage: analyze.py --runs DIR [DIR...] --tokens TOKENS.json [--out DIR]
       analyze.py --selftest
"""
import argparse, json, math, pathlib, random, statistics, sys

# ---- preregistered constants (PREREG.md §Thresholds); do not change after the first confirmatory run ----
SEED = 20261205
BOOT = 10_000
ALPHA = 0.05
CONTRASTS = (("C", "A"), ("C", "B"), ("C", "D"))
PRIMARY = {"H1": "W1", "H2": "W2", "H3": "W1", "H4": "W3"}
# ---------------------------------------------------------------------------------------------------


def load(run_roots, tokens):
    rows = []
    for root in run_roots:
        for p in sorted(pathlib.Path(root).glob("e1-*/outcome.json")):
            o = json.load(open(p))
            if o["run"].startswith("e1-pilot-"):
                continue                                    # the pilot is never confirmatory
            t = tokens.get(o["run"])
            if t is None:
                raise SystemExit(f"analyze: no tokens for {o['run']}")
            rows.append(metrics(o, t))
    return rows


def metrics(o, t):
    """Per-run outcome measures (PREREG.md §Measures)."""
    merge = t.get("by_cat", {}).get("merge", {})
    return {
        "run": o["run"], "arm": o["arm"], "workload": o["workload"], "k": o["k"], "taskset": o["taskset"],
        "excluded": bool(o.get("interventions")) or o.get("harness_error", False),
        "tokens": t["total"]["all"],                                         # H1, H4
        "silent_rate": o.get("silent_faults", 0) / o["k"],                   # H2
        "merge_tokens": sum(merge.get(x, 0) for x in ("input_tokens", "output_tokens",
                                                       "cache_creation_input_tokens", "cache_read_input_tokens")),
        "merge_turns": merge.get("messages", 0),                             # H3 (messages in the merge category)
        "all_landed": o.get("all_landed", False),
        "wall_s": o.get("wall_s"),
        "flags": o.get("flags"),
    }


def cell_means(rows, workload, measure):
    """Task set -> arm -> mean over repetitions (excluded runs dropped)."""
    out = {}
    for r in rows:
        if r["workload"] != workload or r["excluded"]:
            continue
        out.setdefault(r["taskset"], {}).setdefault(r["arm"], []).append(r[measure])
    return {ts: {a: statistics.fmean(v) for a, v in arms.items()} for ts, arms in out.items()}


def paired(cells, a, b, log=False):
    """Per task set: a - b (or log(a / b)); only sets with both arms."""
    d = []
    for arms in cells.values():
        if a in arms and b in arms:
            if log:
                if arms[a] > 0 and arms[b] > 0:
                    d.append(math.log(arms[a] / arms[b]))
            else:
                d.append(arms[a] - arms[b])
    return d


def boot(d, rng):
    if not d:
        return None
    ms = sorted(statistics.fmean(rng.choices(d, k=len(d))) for _ in range(BOOT))
    lo, hi = ms[int(0.025 * BOOT)], ms[int(0.975 * BOOT) - 1]
    p = 2 * min(sum(m <= 0 for m in ms), sum(m >= 0 for m in ms)) / BOOT
    return {"n": len(d), "mean": statistics.fmean(d), "lo": lo, "hi": hi, "p": min(1.0, p), "draws": ms}


def holm(ps):
    order = sorted(range(len(ps)), key=lambda i: ps[i])
    adj, run = [0.0] * len(ps), 0.0
    for rank, i in enumerate(order):
        run = max(run, min(1.0, (len(ps) - rank) * ps[i]))
        adj[i] = run
    return adj


def test(rows, hyp, measure, log, want, rng):
    """want = -1: C should be lower. Returns per-contrast estimates and the verdict."""
    w = PRIMARY[hyp]
    cells = cell_means(rows, w, measure)
    res = []
    for a, b in CONTRASTS:
        r = boot(paired(cells, a, b, log), rng)
        res.append({"contrast": f"{a}-{b}", **({k: v for k, v in r.items() if k != "draws"} if r else {"n": 0})})
    ps = [r.get("p", 1.0) for r in res]
    for r, pa in zip(res, holm(ps)):
        r["p_holm"] = pa
        r["supported"] = bool(r["n"]) and pa < ALPHA and (r["hi"] < 0 if want < 0 else r["lo"] > 0)
        if log and r["n"]:
            r["ratio"], r["ratio_lo"], r["ratio_hi"] = math.exp(r["mean"]), math.exp(r["lo"]), math.exp(r["hi"])
    return {"hypothesis": hyp, "workload": w, "measure": measure, "contrasts": res}


def h1_win(rows, rng):
    """H1 counts as a win against X only if W1's saving exceeds W3's tool tax:
    the 2.5th percentile of (saving - tax) over independent bootstraps is above 0,
    with saving = 1 - ratio_W1(C/X) and tax = ratio_W3(C/X) - 1."""
    out = {}
    c1, c3 = cell_means(rows, "W1", "tokens"), cell_means(rows, "W3", "tokens")
    for a, b in CONTRASTS:
        d1, d3 = paired(c1, a, b, True), paired(c3, a, b, True)
        if not d1 or not d3:
            out[f"{a}-{b}"] = None
            continue
        diffs = sorted((1 - math.exp(statistics.fmean(rng.choices(d1, k=len(d1))))) -
                       (math.exp(statistics.fmean(rng.choices(d3, k=len(d3)))) - 1) for _ in range(BOOT))
        out[f"{a}-{b}"] = {"lo": diffs[int(0.025 * BOOT)], "median": diffs[BOOT // 2], "win": diffs[int(0.025 * BOOT)] > 0}
    return out


def analyze(rows):
    rng = random.Random(SEED)
    rep = {"seed": SEED, "boot": BOOT, "alpha": ALPHA, "runs": len(rows),
           "excluded": sum(r["excluded"] for r in rows), "tests": [
               test(rows, "H1", "tokens", True, -1, rng),
               test(rows, "H2", "silent_rate", False, -1, rng),
               test(rows, "H3", "merge_turns", False, -1, rng),
               test(rows, "H4", "tokens", True, -1, rng)]}
    for c in rep["tests"][3]["contrasts"]:      # H4 is an estimate of the tax, not a test
        c.pop("supported", None)
    rep["H1_win_after_tax"] = h1_win(rows, rng)
    # descriptive, per workload and per (workload, k): never pooled across workloads
    desc = {}
    for r in rows:
        if r["excluded"]:
            continue
        key = f"{r['workload']}/k{r['k']}/{r['arm']}"
        d = desc.setdefault(key, {"runs": 0, "tokens": [], "silent_rate": [], "merge_turns": [], "landed": 0, "wall": []})
        d["runs"] += 1; d["tokens"].append(r["tokens"]); d["silent_rate"].append(r["silent_rate"])
        d["merge_turns"].append(r["merge_turns"]); d["landed"] += r["all_landed"]
        if r["wall_s"] is not None and r["all_landed"]:
            d["wall"].append(r["wall_s"])
    rep["descriptive"] = {k: {"runs": v["runs"], "tokens_median": statistics.median(v["tokens"]),
                              "silent_rate_mean": statistics.fmean(v["silent_rate"]),
                              "merge_turns_median": statistics.median(v["merge_turns"]),
                              "all_landed_rate": v["landed"] / v["runs"],
                              "wall_median_s": statistics.median(v["wall"]) if v["wall"] else None}
                          for k, v in sorted(desc.items())}
    fl = [r["flags"] for r in rows if r["flags"] and not r["excluded"]]
    if fl:
        tp, fp, fn = (sum(f[x] for f in fl) for x in ("tp", "fp", "fn"))
        rep["stale_flags_W2_C"] = {"tp": tp, "fp": fp, "fn": fn,
                                   "precision": tp / (tp + fp) if tp + fp else None,
                                   "recall": tp / (tp + fn) if tp + fn else None}
    return rep


def markdown(rep):
    L = [f"# E1 analysis ({rep['runs']} runs, {rep['excluded']} excluded; bootstrap {rep['boot']}, seed {rep['seed']})", ""]
    for t in rep["tests"]:
        L.append(f"## {t['hypothesis']}: {t['measure']} on {t['workload']}")
        L.append("| contrast | n sets | estimate | 95% CI | Holm p | supported |")
        L.append("|---|---|---|---|---|---|")
        for c in t["contrasts"]:
            if not c["n"]:
                L.append(f"| {c['contrast']} | 0 | | | | |"); continue
            est = f"ratio {c['ratio']:.3f}" if "ratio" in c else f"{c['mean']:+.3f}"
            ci = f"[{c['ratio_lo']:.3f}, {c['ratio_hi']:.3f}]" if "ratio" in c else f"[{c['lo']:+.3f}, {c['hi']:+.3f}]"
            L.append(f"| {c['contrast']} | {c['n']} | {est} | {ci} | {c['p_holm']:.4f} | {('yes' if c['supported'] else 'no') if 'supported' in c else 'estimate'} |")
        L.append("")
    L.append("## H1 after the tool tax (W1 saving minus W3 tax)")
    for k, v in rep["H1_win_after_tax"].items():
        L.append(f"- {k}: " + ("no data" if v is None else f"2.5th pct {v['lo']:+.3f}, median {v['median']:+.3f}, win: {'yes' if v['win'] else 'no'}"))
    return "\n".join(L) + "\n"


def selftest():
    """Synthetic runs with a planted effect: C uses 30% fewer tokens on W1 and 5% more on W3,
    halves silent faults on W2; A, B, D identical. The analysis must find exactly that."""
    rng = random.Random(1)
    rows = []
    for w in ("W1", "W2", "W3"):
        for k in (3, 5, 8):
            for s in range(10):
                base = rng.uniform(2e5, 2e6) * k
                for arm in "ABCD":
                    for rep in range(3):
                        f = {"W1": 0.7, "W2": 1.0, "W3": 1.05}[w] if arm == "C" else 1.0
                        sr = (0.5 if arm != "C" else 0.25) if w == "W2" else 0.0
                        rows.append({"run": f"x-{arm}-{w}-k{k}-s{s}-r{rep}", "arm": arm, "workload": w, "k": k,
                                     "taskset": f"{w}-k{k}-s{s:02d}", "excluded": False,
                                     "tokens": base * f * rng.uniform(0.9, 1.1),
                                     "silent_rate": min(1, max(0, sr + rng.uniform(-0.1, 0.1))),
                                     "merge_turns": rng.uniform(5, 15) * (0.6 if arm == "C" else 1.0),
                                     "all_landed": True, "wall_s": 1000.0, "flags": None})
    rep = analyze(rows)
    t = {x["hypothesis"]: x for x in rep["tests"]}
    assert all(c["supported"] for c in t["H1"]["contrasts"]), t["H1"]
    assert all(c["supported"] for c in t["H2"]["contrasts"]), t["H2"]
    assert all(c["supported"] for c in t["H3"]["contrasts"]), t["H3"]
    assert all(1.0 < c["ratio"] < 1.1 for c in t["H4"]["contrasts"]), t["H4"]   # the planted 5% tax
    assert all(v["win"] for v in rep["H1_win_after_tax"].values())
    # and no effect where none is planted
    for r in rows:
        if r["arm"] == "C":
            r["tokens"] = r["tokens"] / {"W1": 0.7, "W2": 1.0, "W3": 1.05}[r["workload"]]
    rep0 = analyze(rows)
    assert not any(c["supported"] for c in rep0["tests"][0]["contrasts"]), rep0["tests"][0]
    print("selftest ok")
    print(markdown(rep))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", nargs="*")
    ap.add_argument("--tokens")
    ap.add_argument("--out", default=".")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        selftest(); sys.exit(0)
    rows = load(a.runs, json.load(open(a.tokens)))
    rep = analyze(rows)
    out = pathlib.Path(a.out)
    json.dump(rep, open(out / "report.json", "w"), indent=1)
    (out / "report.md").write_text(markdown(rep))
    print(markdown(rep))
