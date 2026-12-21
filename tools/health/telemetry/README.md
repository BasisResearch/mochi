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
