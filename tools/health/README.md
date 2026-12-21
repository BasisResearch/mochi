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
  route, had main red, or a kind an agent waits on crossed `--slow-ms`.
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

## What the journal cannot tell

Stated in the output rather than left to be inferred from a gap:

* A **cap refusal is a separate line** naming a kind but no request id, so caps
  are counted on their own and never attributed to the request they refused.
* A refusal the journal ties to no reason is `unknown-reason`, and the page says
  how many there were.
* **`child_peak_mb` is not in the lines yet.** Where it appears it is read.
* **An unknown-route 404 is not a failure.** On the box, most refusals in a day
  are `kind=http … reason=unknown-route` — 37 refusals of which about a dozen
  were real — so they are counted apart. Adding them together would overstate
  the problems threefold.
* **Main's red time** comes from the statement verdicts, not the journal; with
  no verdict history it is reported as not measured rather than zero.
