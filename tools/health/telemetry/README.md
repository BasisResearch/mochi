# Public telemetry

Run `sh tools/health/telemetry/install.sh` on the server after installing tools/health.
The independent timer publishes /telemetry/ every 15 minutes. Caddy serves the
static directory and redirects /telemetry to it. Reload for a fresh snapshot.

Only the public mochi unit is queried. The page contains numeric summaries and
fixed operation labels. Private health files are never input. Before making Mochi
private, disable mochi-telemetry.timer and remove the generated index.html.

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
