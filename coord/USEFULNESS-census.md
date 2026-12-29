# Where agents lose time in Mochi: census, 2026-12-29

Sources: agent transcripts on vibux, last 4 days (221 files, 60 with Mochi or git calls, copies of the
same session removed); client telemetry on vibux, 2026-12-27 20:39 to 2026-12-29 01:01, released
builds only; `mochid-host` journal, last 24 h. Transcript times are wall time of the tool call.

## Waiting, vibux transcripts (about 208 minutes in 4 days)

| op | calls | p50 s | p90 s | total min |
|---|---|---|---|---|
| land | 47 | 52 | 189 | 56 |
| refresh | 28 | 57 | 160 | 32 |
| log | 71 | 5 | 82 | 26 |
| workspace new | 44 | 15 | 64 | 21 |
| workspace status | 46 | 15 | 63 | 16 |
| build-cache | 13 | 51 | 92 | 13 |
| resolve | 6 | 100 | 181 | 10 |

A call that runs other commands too counts whole. The Mac is smaller: about an hour in total.

On the server, planning is 41.2 of refresh's 41.7 s mean and 24.5 of land's 30.6 s (Mochi Perf owns this).

## Failures

- Client telemetry shows none in 100,101 rows because the vibux recorder rejects them. A failing
  client adds a project and a message; the installed recorder accepts 5 fields and 80 bytes. The
  tree's recorder accepts both; it was never installed on vibux.
- 93.7% of rows (93,792) come from unnumbered test builds. They push agents' rows out of the
  100,000-row table and, at up to 9,417 an hour, reach a one-thread recorder capped at 50 a second.
- Main forked: 8 refresh or workspace-new calls refused for want of a joined-tree check. After a
  refused refresh the next good one came as much as 298 minutes later (other work included).
- Commands that did not know their store or remote: 9 on vibux. `history`, `blame` and `show N` ask
  for --remote inside a workspace that has recorded it.
- Server refusals in 4 days: 8 `status` and 3 `diff-basis` on the time cap, 2 `land` on memory.

## Other

- 278 workspaces on vibux, most untouched for over 3 days. How many hold unlanded edits: not measured.
- A 12.2 GB client job ran 41 times (2.5 to 15 min each, 5.5 h) in 28 h. Its size and the unit's
  13.2 GB peak point to `mochi-host-forge@mochi`; not traced.

## Added later the same day

- The recorder was replaced after change 2224; failures are now recorded.
- Load on vibux costs agents time whatever the build. With several full suites running, the median
  `workspace status` rose from about 250 ms (22:00) to 990 ms (03:00), and `log` from about 200 to 600 ms.
- Stale flags are rare: 9 of the last 100 changes were stale without a conflict, and 5 of those came
  from the 2220 fork. Not worth work now.
- Comparing builds with "25% and 500 ms worse" flags `land` about 40% of the time when a build is
  compared with itself. tools/health/telemetry/regress.py uses a shuffle test per project instead.
