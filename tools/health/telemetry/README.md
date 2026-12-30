# Public telemetry

Run `sh tools/health/telemetry/install.sh` on the server after installing tools/health.
The independent timer publishes /telemetry/ every 15 minutes. Caddy serves the
static directory and redirects /telemetry to it.

All mochid units contribute anonymous summaries. Numbered clients send a bounded
traced record to the HTTPS endpoint. Client analysis lives on the private site.
The record carries an operation, build, outcome class, elapsed time, peak RSS,
project and pseudonymous agent
and host IDs. The client hashes identity before sending it. Workspace commands
use the explicit landing agent or workspace owner. A successful landing with
an explicit agent records its digest in workspace metadata. Commands outside
workspaces use the automation or Cove session identity when present, or a
host-scoped identity. The client never sends email addresses, full remote
URLs, or raw diagnostic text in v2.

A numbered client assigns an invocation ID and adds a numbered `Mochi-Trace`
header to each HTTP request. The daemon writes it into the completion record.
The site joins these IDs, uses the journal unit as the hosted project name, and
uses the store-derived ID to bring together named and loopback URLs. A local
store uses its first submit ID. An unreachable target with no recorded ID
is grouped by its endpoint.

Historical rows show their original exit classes and attribution coverage.
The recorder accepts one format for numbered builds and retains one row per
invocation.
Reports are best effort and unauthenticated. The public page stays aggregate.
The private report shows pseudonyms and phase data, with missing joins and
unmeasured phases visibly marked. Collectors keep at most 100255 samples.

## Private telemetry windows on vibux

Run the analysis on the host with the client database and journal.

```sh
~/.local/bin/mosshi-run vibux -t 30 -- '~/.nix-profile/bin/python3 -B ~/mochi-host/telemetry/telemetry_window.py --since 1h'
```

Use `--since 15m`, `--since release`, or a custom range such as
`--since 2026-12-30T13:00Z --until 2026-12-30T14:00Z`. Omit the time
to select midnight UTC on either bound. The last numbered
client publication is read from `~/mochi-host/www/mochi/dl/current`.
The analysis compares adjacent, equal-length windows. Each includes its
start and excludes its end. A timestamp without an offset is UTC.
The output marks comparisons that start before the earliest retained sample.

The command and the private page show counts, p50/p90/p99 and error classes
by command, project, agent and host. They include client builds, the ten
slowest commands and joined phases in the land and refresh p99 tails.
Client network phases can overlap. The commit phase includes writer
validation, durability and publication. `check_ms` measures checker
preparation outside the writer. `queue_ms` sums planner-turn, planner-slot
and writer-queue waits. HTTP admission and body intake are separate.

Install `tools/telemetry_window.py` as
`~/mochi-host/telemetry/telemetry_window.py`. Substitute the recorder's
Python path for `@PYTHON@` in the report and window user service files.
Enable the window service and replace the old report timer with the
quarter-hour timer. The window service listens on 127.0.0.1:7893. Add
`private-report.caddy` to the tailnet-only site. The public proxy still
forwards only `/telemetry/v1/cli` to the recorder. The private page at
`/telemetry/window` defaults to the last hour. Yesterday UTC selects the
same time-range inputs.

The existing report unit now runs 30 seconds after each UTC quarter-hour.
It compares the last two complete windows. It logs one
`MOCHI_TELEMETRY_ALERT` line per command if each window has 20 samples and
p99 rises by at least 20% and 200 ms, or error rate rises by at least five
percentage points. The line includes both sample counts, p99s and rates.

```sh
journalctl --user -u mochi-host-telemetry-report.service -g '^MOCHI_TELEMETRY_ALERT'
```

## Public snapshots

The read covers up to 24 hours of retained journal messages, dated by completion.
A scan over 100,000 messages fails and leaves the last snapshot marked delayed
after 35 minutes. Timings exclude unfinished or killed requests. Phase and child
memory fields depend on the daemon version. Run python3 -B test_telemetry.py here.

Release history uses the last 30 days of retained journal entries. It includes
answered requests only. The collector links each systemd invocation to the
installed build after checking the running executable and numbered checkout.
The association is private in /var/lib/mochi-telemetry/builds.json. Missed
invocations still contribute to daily totals. The separate history scan also
has a 100,000-message cap. Compare similar workloads before attributing changes
to a release. The daily series uses UTC and includes the partial current day.
