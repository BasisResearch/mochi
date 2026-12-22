#!/usr/bin/env python3
"""Mochi health: how the fleet's use of Mochi is going, per project and per day.

Kiran asked whether we have telemetry -- whether this is efficient and where the
issues are -- and then, because the git hook now steers every project to Mochi,
that it be built for tens to hundreds of projects. So:

  * projects come from the REGISTRY (`registry.py`), never a list in this file;
  * each daemon's journal is read INCREMENTALLY from a stored cursor, so a run
    costs what arrived in the last 15 minutes, not the history;
  * a run folds its window into a per-day ROLLUP and keeps no per-request state,
    so a day costs the same whether a project served ten requests or a million;
  * rollups older than `--keep-days` are dropped;
  * the summary lists only projects with something to act on, plus totals;
  * the output is private: its own directory, mode 0700, never under
    /var/www/mochi, and a project named in `projects.private` is not named on
    the page at all;
  * `--cost` reports CPU per project per run, which is the number to watch as
    the project count grows.

  mochi_health.py --state /var/lib/mochi-health --out-dir /srv/mochi-health
  mochi_health.py --journal FILE --project demo --day 2026-12-19 --print
"""
import argparse
import json
import os
import resource
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import journal                                                      # noqa: E402
import registry                                                     # noqa: E402
import render                                                       # noqa: E402
import store                                                        # noqa: E402

CURSOR_PREFIX = "-- cursor: "


def read_since(unit, cursor, max_lines=200000):
    """New journal lines for one unit, and where the journal got to.

    `--after-cursor` resumes exactly where the last run stopped; `--show-cursor`
    prints the new position on the last line. With no cursor yet this takes only
    the current day, so a first run on a box with months of journal does not read
    all of it."""
    cmd = ["journalctl", "-u", unit, "-o", "cat", "--show-cursor", "--no-pager"]
    cmd += (["--after-cursor", cursor] if cursor
            else ["--since", time.strftime("%Y-%m-%d 00:00:00")])
    cmd += ["-n", str(max_lines)]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    except Exception as e:
        return None, None, str(e)
    if r.returncode != 0:
        return None, None, (r.stderr or "exit %d" % r.returncode).strip()[:200]
    lines, cur = [], None
    for line in r.stdout.splitlines():
        if line.startswith(CURSOR_PREFIX):
            cur = line[len(CURSOR_PREFIX):].strip()
        else:
            lines.append(line)
    return lines, cur, None


def present(roll, red_minutes=None):
    """A rollup as the page and the text want it: percentiles out of the digests."""
    kinds = {}
    for k, v in roll["kinds"].items():
        kinds[k] = {"count": v["count"],
                    "p50_ms": store.hist_pct(v["hist"], .50, v["max_ms"]),
                    "p95_ms": store.hist_pct(v["hist"], .95, v["max_ms"]),
                    "max_ms": v["max_ms"]}
    real = sum(n for r, n in roll["refusals"].items() if r != "unknown-reason")
    unknown = roll["refusals"].get("unknown-reason", 0)
    return {
        "project": roll["project"], "day": roll["day"], "requests": roll["requests"],
        "kinds": kinds, "refusals": roll["refusals"], "http_404": roll.get("http_404", 0),
        "cap_reasons": roll.get("cap_reasons", {}), "landings": roll["landings"],
        "plan_stalls": roll.get("plan_stalls"),
        "writer_stalls": roll.get("writer_stalls"),
        # Legacy JSON key. This measures all concurrent requests.
        "queue_depth": {"p95": store.hist_pct(roll["queue"]["hist"], .95, roll["queue"]["max"]),
                        "max": roll["queue"]["max"]},
        "agents": dict(sorted(roll["agents"].items(), key=lambda kv: -kv[1])[:10]),
        "main_red_minutes": red_minutes,
        "unknown_note": ("Not measured: %d refusal(s) whose reason the journal does not tie to "
                         "a request; %d cap line(s) name a kind but no request id; main red %s."
                         % (unknown, sum(roll.get("cap_reasons", {}).values()),
                            "%d min" % red_minutes if red_minutes is not None
                            else "no verdict history given")),
        "_real_refusals": real,
    }


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--state", default="/var/lib/mochi-health")
    ap.add_argument("--out-dir")
    ap.add_argument("--registry", default=registry.REGISTRY)
    ap.add_argument("--mochid", default=registry.MOCHID)
    ap.add_argument("--keep-days", type=int, default=30)
    ap.add_argument("--slow-ms", type=int, default=30000)
    ap.add_argument("--reports", help="a collect_reports.py output to fold in")
    ap.add_argument("--journal", help="a captured journal file instead of journalctl")
    ap.add_argument("--project", default="demo")
    ap.add_argument("--day")
    ap.add_argument("--all", action="store_true", help="list quiet projects too")
    ap.add_argument("--cost", action="store_true", help="report CPU per project per run")
    ap.add_argument("--print", dest="show", action="store_true")
    a = ap.parse_args(argv)

    t0 = time.monotonic()
    c0 = resource.getrusage(resource.RUSAGE_SELF)
    st = store.State(a.state)
    rows, errors = [], []

    if a.journal:                                   # the gate's path: one captured file
        with open(a.journal, encoding="utf-8") as f:
            reqs, notes = journal.parse(f.read().splitlines())
        day = a.day or time.strftime("%Y-%m-%d")
        roll = store.fold(st.rollup(a.project, day), reqs, notes, journal.reason_of)
        st.save_rollup(roll)
        projects = [{"name": a.project, "private": False}]
    else:
        projects = registry.projects(a.registry, a.mochid)
        if not projects:
            errors.append("no projects: the registry %s could not be read" % a.registry)
        day = time.strftime("%Y-%m-%d")
        for p in projects:
            lines, cur, err = read_since(p["unit"], st.cursor(p["unit"]))
            if err is not None:
                errors.append("%s: %s" % (p["unit"], err))
                continue
            reqs, notes = journal.parse(lines)
            roll = store.fold(st.rollup(p["name"], day), reqs, notes, journal.reason_of)
            st.save_rollup(roll)
            st.set_cursor(p["unit"], cur)           # only after the fold is saved
    rolls = st.days(a.keep_days)
    days = [present(r) for r in rolls]

    reports = None
    if a.reports and os.path.exists(a.reports):
        try:
            with open(a.reports, encoding="utf-8") as f:
                reports = json.load(f)
        except (OSError, ValueError):
            reports = None

    cpu = (resource.getrusage(resource.RUSAGE_SELF).ru_utime - c0.ru_utime
           + resource.getrusage(resource.RUSAGE_SELF).ru_stime - c0.ru_stime)
    cost = {"projects": len(projects), "wall_s": round(time.monotonic() - t0, 3),
            "cpu_s": round(cpu, 3),
            "cpu_s_per_project": round(cpu / max(1, len(projects)), 4)}

    text = render.summary_text(days, reports, a.slow_ms, a.all)
    if a.cost:
        text += ("\ncost: %(cpu_s)s s CPU over %(projects)d project(s) = "
                 "%(cpu_s_per_project)s s each (%(wall_s)s s wall)\n" % cost)
    if errors:
        text += "\nerrors:\n" + "".join("  %s\n" % e for e in errors)

    if a.show or not a.out_dir:
        sys.stdout.write(text)
        return 1 if errors else 0

    os.makedirs(a.out_dir, mode=0o700, exist_ok=True)
    os.chmod(a.out_dir, 0o700)
    generated = time.strftime("%Y-%m-%d %H:%M %Z")
    public = registry.public_names(projects) if not a.journal else None
    with open(os.path.join(a.out_dir, "health.json"), "w", encoding="utf-8") as f:
        json.dump({"generated": generated, "private": True, "cost": cost,
                   "errors": errors, "days": days}, f, indent=1, ensure_ascii=False)
        f.write("\n")
    with open(os.path.join(a.out_dir, "health.html"), "w", encoding="utf-8") as f:
        f.write(render.page(days, reports, generated, public, a.slow_ms))
    with open(os.path.join(a.out_dir, "summary.txt"), "w", encoding="utf-8") as f:
        f.write(text)
    for n in ("health.json", "health.html", "summary.txt"):
        os.chmod(os.path.join(a.out_dir, n), 0o600)
    print("wrote health.json, health.html, summary.txt to %s (%d project-day rows, "
          "%s s CPU over %d project(s))"
          % (a.out_dir, len(days), cost["cpu_s"], cost["projects"]))
    for e in errors:
        print("  error: %s" % e)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
