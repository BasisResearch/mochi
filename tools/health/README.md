# Mochi health

Per project and per day: how much the fleet asks of Mochi, how long it takes,
what gets refused and why, how deep the queue gets, which agents are doing the
work, and how long main spent red. Plus the reports agents file with
`mochi-report`.

It runs on the box, where the journals are, and the same code runs off a
captured journal file, which is how `tools/fuzz/regress/health_metrics.sh`
checks it.

    tools/health/install.sh            # on the box, as root
    cat /srv/mochi-health/summary.txt  # the daily read

## Built for many projects

The git hook steers every project to Mochi, so this is built for tens to
hundreds of them rather than the three that exist today:

* **Discovery** is from the registry (`/etc/mochid/projects` via
  `mochid projects list`), never a list in the code. A new project appears in
  the view on the next run without anyone editing anything.
* **Reading is incremental.** Each daemon has a journal cursor
  (`journalctl --after-cursor … --show-cursor`), so a run costs what arrived in
  the last fifteen minutes, not the history. The cursor advances only after the
  lines it covers are folded in, so a crashed run re-reads a little rather than
  losing a window.
* **Storage is bounded.** A run folds its window into that day's rollup and
  keeps nothing per request: counts, a power-of-two latency histogram, and
  tallies. A day costs the same whether a project served ten requests or a
  million — the gate checks that a second fold of the same window does not grow
  the file. Rollups older than `--keep-days` (30) are dropped each run.
* **The summary is problems-first.** Projects with nothing to act on are one
  counted line; `--all` lists them. A project is "worth reading" when it refused
  a landing, hit a cap, refused a request for a reason other than an unknown
  route, logged a slow plan or writer, had main red, or a kind an agent waits
  on crossed `--slow-ms`.
* **Cost** is reported by `--cost` as CPU per project per run, which is the
  number to watch as the project count grows.

## Private

Everything is written under `/srv/mochi-health` and `/var/lib/mochi-health`,
both `0700`, and **neither is under `/var/www/mochi`**, so the public forge
never serves it. The agent reports in particular quote whatever an agent pasted.
A project the registry marks `private` (its fifth field, board H12) -- or one named
in the pre-column `projects.private` beside the registry, which is still honoured and
unioned with it -- is not named on the
page at all. Read it over ssh, or put it behind an authenticated vhost of its
own.

## Landing counts

For `agent:land` and `agent:resolve`, `durable=1` records a published change.
An answered request with `durable=0`, such as an idempotent retry, counts
towards request volume and latency only. A refusal still counts as refused.
For older lines without `durable`, health counts each answered land or
resolve as committed. Those older counts can include retries.

## Planning caps and long waits

Each finished plan uses the job's recorded outcome. Both the mapped and loaded
handlers use the same completion path for direct and queued replies.

* `outcome=refused:time` and `outcome=refused:memory` identify the request
  that hit a planning cap. `plan_limit_ms` and `plan_limit_mb` report the
  configured limits in milliseconds and MiB. A retry can have a shorter budget.
  Request duration includes queueing. Parent RSS cannot measure a child's peak.
* `outcome=refused:plan` means the planner returned no usable plan.
  Health keeps this separate from time and memory refusals.
* The older standalone cap diagnostics populate `cap_reasons`. They can
  describe the same refusal as a completion. Never add these counts together.
  Health leaves historical `answered` records unchanged.

The watchdog checks two independent conditions about once a second. Each
emits at most one line per minute per daemon after 30 seconds. These are
age warnings. A healthy but slow operation can trigger one.

* `plan-stall` covers active planning attempts, including mapped children
  before enqueue. `slow_plans` counts attempts at least 30 seconds old.
  `slow_children` counts how many of those are currently in a child. The
  line identifies the oldest such child, or the oldest slow parent if none.
  `elapsed_ms` and `budget_ms` cover that attempt, including preparation.
  Use `request_id` to find the completion in the same daemon session.
* `writer-stall` fires when the current turn or the oldest queue wait
  reaches 30 seconds. `writer_ms` starts on selection, `phase_ms` on entry
  to the named phase. `queued` excludes the active writer and counts tickets
  from enqueue until selection, including tickets held by the loaded worker.
  `oldest_ms` is the longest current wait. `phase=queue` with `writer_id=-`
  means no ticket has been selected. The writer can stay busy after a
  watchdog refusal until it returns to the receive loop.

Both lines omit workspace names, paths and request data. A request can
appear in both. Health retains only sample counts and independent maxima
in `plan_stalls` and `writer_stalls`. These are historical samples, so a
warning can remain in the daily summary after recovery. The legacy
`queue_depth` JSON field measures concurrent requests across all lanes.
For durations beyond the histogram range the percentile upper bound is
the observed maximum.

Run the standalone tests from the repository root with a populated Lean
cache. They use synthetic attempts, timestamps and journal windows.

    python3 -B tools/health/test_writer.py
    (cd spec && export LEAN_NUM_THREADS=2 && lake env lean -o .lake/build/lib/lean/Mochid.olean Mochid.lean && lake env lean ../tools/health/WriterWatchTest.lean)

## What the journal cannot tell

Stated in the output rather than left to be inferred from a gap:

* A refusal the journal ties to no reason is `unknown-reason`, and the page says
  how many there were.
* **`child_peak_mb` is not in the lines yet.** Where it appears it is read.
* **An unknown-route 404 is not a failure.** On the box, most refusals in a day
  are `kind=http … reason=unknown-route` — 37 refusals of which about a dozen
  were real — so they are counted apart. Adding them together would overstate
  the problems threefold.
* **Main's red time** comes from the statement verdicts, not the journal; with
  no verdict history it is reported as not measured rather than zero.
