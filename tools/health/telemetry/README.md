# Public telemetry

Run `sh tools/health/telemetry/install.sh` on the server after installing tools/health.
The independent timer publishes /telemetry/ every 15 minutes. Caddy serves the
static directory and redirects /telemetry to it. Reload for a fresh snapshot.

All mochid and mochid-project units contribute anonymous summaries. The CLI
panel is independent of the registry. Updated clients send one best-effort
HTTPS POST on normal completion, including local and private stores. Set
MOCHI_TELEMETRY=0 to disable. Payload fields are a fixed operation label,
elapsed ms, peak RSS in MiB, exit code and client build, then numeric facts
where known: net, reads, hook, stale, cache (see FACTS in cli_metrics.py). Unnumbered (test or
development) builds do not report, and the recorder drops reports from older ones that do. A landing that exits 3 sends its `flags:` line. Newer clients
also send the hosted project label, and on nonzero exits up to 240 characters of diagnostic
text. The recorder adds its machine's load. Labels of successful reports stay in the
database; the public page does not show them. `regress.py` compares the two newest builds
per operation and project, using only samples taken while the machine was not overloaded. These public messages can contain
workspace names, paths or other project data. Filtering common credential
markers is best effort. Disable reporting for sensitive work. Update the Caddy
body limit (1200 bytes) and restart the collector before publishing clients.
The collector adds nullable columns on startup. Old reports retain exit codes only. Transport exposes the
source IP to the receiver. Version probes, early mread execs, offline machines
and systems without /usr/bin/curl or /run/current-system/sw/bin/curl do not report. Never add the two panels.
Reports are unauthenticated and unverified. Store at most 100255 samples
and display the last day. The receiver uses the Caddyfile in tools/site/mochid.
The combined journal series changes scope when upgrading from single-unit collection.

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
