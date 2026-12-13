# C27-T: five-row follow-up on deployed source 759

All five operations still lose wall time to Git. These are one paired sample
per operation on the same Cove production-copy content as the 731 baseline.
The unchanged published 759 source was rebuilt locally: archive SHA256
`ff08d73d14552d13e428c0483e6b5c4e1200bdb34fca57478f52ee0c4cbfb583`.
The exact box ELF remains unavailable; this is source-equivalent measurement.
Both measured ELF hashes, full commands, raw samples, boot and memory windows,
checks and immutable fixture hashes are in [the results](C27-T-scoreboard-759-results.json).
No production mutations were used.

The [existing harness](../tools/diag/c27-scoreboard/README.md) ran two private
loopback copies at nice 10, serialized under the shared heavy-test lock:
`--stage writes --skip pull` and `--stage reads --skip clone --skip pull-clean`,
with unmodified 759 client and daemon, `--hot` and the default daemon limits.
Only the five requested rows are selected below; every executed command is
retained in `all_samples`. Timing blocks for subprocess completion and output
checks, using `perf_counter_ns` plus GNU time. This is a shared host, with no
statistical regression claim from one sample. Git's land sample is 0.116 s here
versus 0.041 s in 731, so changes in the time ratios alone do not measure a Mochi speedup.

Wall is the median completed subprocess time; RSS is the maximum kernel peak across samples. MiB = 2²⁰ bytes. Ratios are Mochi/Git; values above 1 lose. For mixed outcomes, wall and ratios use successful samples and failed counts stay visible. RSS includes all attempts. Daemon tree RSS is a sampled sum and double-counts shared fork pages.

| Operation | n M/G | Mochi wall s | Git wall s | Time × | Client RSS MiB M/G | RSS × | Daemon tree MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| show | 1/1 | 2.234980 | 0.003317 | 673.88 | 76.44/7.09 | 10.78 | 4364.91 |
| land | 1/1 | 12.048803 | 0.115677 | 104.16 | 95.71/10.33 | 9.27 | 9371.87 |
| refresh | 1/1 | 32.692079 | 0.031924 | 1024.05 | 95.91/12.33 | 7.78 | 11695.78 |
| resolve | 1/1 | 57.548694 | 0.040639 | 1416.08 | 95.95/11.37 | 8.44 | 10205.93 |
| conflicts | 1/1 | 29.470984 | 0.004691 | 6281.87 | 13.91/5.79 | 2.40 | 9654.33 |

Operations where Mochi loses (equality also fails the strict bar):

- show: time 673.88×, client RSS 10.78×
- land: time 104.16×, client RSS 9.27×
- refresh: time 1024.05×, client RSS 7.78×
- resolve: time 1416.08×, client RSS 8.44×
- conflicts: time 6281.87×, client RSS 2.40×


The matched 731 →759 Mochi wall times are conflicts 24.123 →29.471 s, resolve 74.481 →57.549 s, refresh 34.986 →32.692 s, land 14.363 →12.049 s, and show 2.865 →2.235 s.

c27t-cove-759-writes: boot 39.555 s, individual-process kernel peak 7,309,728KiB, sampled tree peak 11,976,480KiB. c27t-cove-759-reads: boot 53.216 s, individual-process kernel peak 6,448,120KiB, sampled tree peak 10,954,980KiB. The legacy loaded-state daemon remains over the 1,000,000,000-byte service bar. The opt-in footprint daemon was not selected in this comparison.

open-conflict visibility precondition: 45.525865 s (outside command timing).

closed-conflict visibility postcondition: 51.048304 s (outside command timing).

Full clone/pull client corrections are measured separately in [the proved client fix](C27-T-client-pull.md); the five 759 rows use the unmodified 759 client. The existing executable/symlink mode gap remains visible in raw checks.
