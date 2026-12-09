#!/usr/bin/env python3
"""The budget's hard stop for a live claude-harness run (as root on the box).

  budget_watch.py RUN_DIR [--status FILE] [--profile P] [--cap TOKENS] [--run-cap TOKENS] [--week-stop PCT]
                 [--week-points N]
                 [--every S] [--margin S]

Every --every seconds (default 5) it meters the run (meter.py: the run's tokens into run.json, the
budget into the status file) and stops the run's agents when the weighted total, plus what the
current rate would add in --margin seconds (default 30), reaches the cap:
  --cap      the whole budget, in weighted (first-pair-equivalent) tokens; default meter.CAP_TOKENS
  --run-cap  this run alone, in weighted tokens (optional)
  --week-stop  the account's weekly usage, as the status line reports it (usage.jsonl `seven_day`), at
             which to stop (optional; the figure is coarse and lags, so leave a point of slack)
  --week-points  stop when the week figure has risen this many points since the run's first status
             line (optional; same lag as --week-stop)
  --profile  the agent-profile whose runs the budget counts (default `second`, E1's account)
The rate is the weighted spend over the last 30 s. The margin covers the next check and the kill:
the 60 s watcher it replaces let three Haiku agents (~2M weighted tokens a minute) overshoot the
cap by 3 points (e1-pilot-A-W1-k3-s00-r1, 2026-12-08).

On a stop: every eval agent process is killed (one run at a time on the box), <run>/budget_stop is
touched and a budget_stop event logged. It prints a line a minute and ends when <run>/finished
appears. Then kill the termlings and the Mac attaches as claude_driver.md says, so nothing restarts.
"""
import argparse, collections, json, pathlib, subprocess, sys, time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import meter  # noqa: E402


def run_weighted(rd):
    t = (json.load(open(rd / "run.json")).get("tokens") or {}).get("total") or {}
    return t.get("weighted") or 0


def stop(rd, why):
    subprocess.run(["pkill", "-u", "evals", "-f", "claude"])
    (rd / "budget_stop").touch()
    subprocess.run([str(rd / "bin" / "event"), "budget_stop"] + [f"{k}={v}" for k, v in why.items()], cwd=rd)
    print("BUDGET STOP:", json.dumps(why), flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("run")
    ap.add_argument("--status", default="/root/e1-status.json")
    ap.add_argument("--cap", type=int, default=meter.CAP_TOKENS)
    ap.add_argument("--run-cap", type=int)
    ap.add_argument("--week-stop", type=float)
    ap.add_argument("--week-points", type=float)
    ap.add_argument("--profile", default="second")
    ap.add_argument("--every", type=float, default=5)
    ap.add_argument("--margin", type=float, default=30)
    a = ap.parse_args()
    rd = pathlib.Path(a.run).resolve()
    hist = collections.deque()          # (time, total weighted)
    last_print = 0
    while not (rd / "finished").exists():
        try:
            meter.meter([rd])
            b = meter.update_status(a.status, [rd.parent], a.profile)
        except Exception as e:          # a half-written transcript or run.json: try again next pass
            print("meter failed:", e, flush=True)
            time.sleep(a.every)
            continue
        now, used, mine = time.time(), b["tokens"], run_weighted(rd)
        hist.append((now, used))
        while hist and now - hist[0][0] > 30:
            hist.popleft()
        rate = (used - hist[0][1]) / (now - hist[0][0]) if now > hist[0][0] else 0.0
        ahead = rate * a.margin
        why = None
        if used + ahead >= a.cap:
            why = {"reason": "cap", "used": used, "cap": a.cap}
        elif a.run_cap and mine + ahead >= a.run_cap:
            why = {"reason": "run_cap", "run_used": mine, "run_cap": a.run_cap}
        u = meter.usage(rd)
        week = u["week_end_pct"]
        if not why and a.week_points is not None and u["week_delta_pct"] is not None and u["week_delta_pct"] >= a.week_points:
            why = {"reason": "week_points", "week_start": u["week_start_pct"], "week_pct": week, "week_points": a.week_points}
        if not why and a.week_stop is not None and week is not None and week >= a.week_stop:
            why = {"reason": "week_stop", "week_pct": week, "week_stop": a.week_stop}
        if why:
            why.update(rate_per_min=int(rate * 60), used_pct=b["used_pct"])
            stop(rd, why)
            return
        if now - last_print >= 60:
            print(time.strftime("%H:%M:%S"), f"used={used / 1e6:.2f}M ({b['used_pct']}%) run={mine / 1e6:.2f}M "
                  f"rate={rate * 60 / 1e6:.2f}M/min", flush=True)
            last_print = now
        time.sleep(a.every)
    print("finished: watcher done", flush=True)


if __name__ == "__main__":
    main()
