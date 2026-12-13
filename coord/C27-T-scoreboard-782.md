# C27-T: build 782 follow-up

All five requested operations still lose wall time to Git. The client is the
**exact published Linux 782 ELF**, SHA256 `27dff6a4b581e0d0a8b5486cf95f50da60dc017b85696c0cdde23dbfd6a5943e`,
running unchanged through the NixOS host's glibc 2.42 loader. The daemon is locally rebuilt
from the unchanged published 782 source (archive SHA256
`b4baef561f8275d1f140c2602d4dcf4075a043892e7814aba3bc625ddafcccd4`); the box daemon ELF is unavailable.
The loader wrapper, source and ELF identities, complete commands, raw samples,
boot/memory windows, output hashes and checks are in
[the saved results](C27-T-scoreboard-782-results.json).

Production requests on 2026-12-13 at 14:20 UTC used the registered Cove URL,
`https://mochi.kirancodes.me/cove`. **That endpoint currently serves an empty
store**, confirmed by zero-byte clone objects/log, its forge API and its static
page. Therefore production-sized Cove clone/pull success cannot be certified
there. These are the actual production results, not full-Cove timings:

| Operation | Wall s | Client peak MiB | Result |
| --- | ---: | ---: | --- |
| clone | 0.434803 | 14.82 | success |
| pull-clean | 0.444250 | 15.37 | success |
| pull-populated-fixture | 20.628527 | 674.15 | non-prefix refusal; receiver unchanged |

There was no HTTP 413. The populated-fixture refusal is the correct exact-prefix
check against an empty remote; its local store stayed byte-identical. The two
successful production operations transfer zero store bytes. Existing board
decision C27-T-copy-head records the routing/store limitation and the default:
retain the pinned full-Cove copy, make no production mutations, and disclose the
identity mismatch until the populated production endpoint is confirmed.

The same published client against the rebuilt 782 daemon on a **private full
Cove copy** (16,894 changes, 291,350,845 store bytes) completed all three transfer
cases with **mismatches 0** and exact objects/log SHA256 after every operation:

| Operation | Wall s | Client peak MiB | Result |
| --- | ---: | ---: | --- |
| clone | 24.346559 | 883.89 | success |
| pull-clean | 30.845952 | 675.55 | success |
| pull | 50.607848 | 773.68 | success |

All three full-Cove client peaks are below 1,000,000,000 bytes. These are
loopback measurements of the populated fixture, distinct from the empty
production endpoint. The delta is one controlled remote change; production
received no mutations.

The paired five-row rerun uses the original pinned Cove/Git content and the
existing forced-work harness: blocking subprocess waits, regular-file output,
`perf_counter_ns` and GNU-time kernel peak RSS. Two fresh private copies run
`--stage writes --skip pull` and
`--stage reads --skip clone --skip pull-clean`. Client/daemon software is 782;
the workspace's later refresh to head 793 only carries documentation and stale
revalidation. Runs are serial under the shared heavy-test lock at nice 10,
`serve --hot`, default daemon limits and explicit `MOCHID_FOOTPRINT=0`, matching
the earlier service-mode comparison. The opt-in footprint daemon is not selected.
One paired sample per row on a shared host describes this run; it is not a
statistical speedup or regression claim.

Wall is the median completed subprocess time; RSS is the maximum kernel peak across samples. MiB = 2²⁰ bytes. Ratios are Mochi/Git; values above 1 lose. For mixed outcomes, wall and ratios use successful samples and failed counts stay visible. RSS includes all attempts. Daemon tree RSS is a sampled sum and double-counts shared fork pages.

| Operation | n M/G | Mochi wall s | Git wall s | Time × | Client RSS MiB M/G | RSS × | Daemon tree MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| show | 1/1 | 2.497859 | 0.003663 | 681.87 | 76.34/6.70 | 11.40 | 4368.60 |
| land | 1/1 | 13.985605 | 0.115676 | 120.90 | 95.95/10.16 | 9.44 | 9389.40 |
| refresh | 1/1 | 31.221263 | 0.038527 | 810.37 | 95.84/12.83 | 7.47 | 11716.86 |
| resolve | 1/1 | 46.536887 | 0.043889 | 1060.32 | 95.98/11.46 | 8.38 | 10480.09 |
| conflicts | 1/1 | 21.954959 | 0.003955 | 5551.24 | 14.00/5.91 | 2.37 | 9639.77 |

Operations where Mochi loses (equality also fails the strict bar):

- show: time 681.87×, client RSS 11.40×
- land: time 120.90×, client RSS 9.44×
- refresh: time 810.37×, client RSS 7.47×
- resolve: time 1060.32×, client RSS 8.38×
- conflicts: time 5551.24×, client RSS 2.37×

The largest individual daemon process kernel peak across the two five-row
runs is **7,332,812 KiB** (6.99 GiB). This fails the
1,000,000,000-byte service limit. Sampled tree RSS double-counts shared fork
pages; the individual kernel peak alone establishes the failure. Daemon boot
and open/closed-conflict visibility probes remain separate setup samples in the
raw evidence. All initial blobs, refresh edits, show bytes and resolved content
match Git; the existing 69 executable/symlink mode differences remain reported.
Original input stores stayed unchanged; all owned daemons stopped on completion.

The exact published client passed all 15 independent bounded-HTTP transfer
regressions and all five harness regressions. The rebuilt 782 source passed 905 build jobs with six threads,
the no-sorry text gate (0) and TCB audit (74 entries/92 files). Fresh-head
revalidation confirms Main, all four 781 modules and the changed Cli dependency
are byte-identical to published 782. This follow-up changes no Lean code.
Revalidation at refreshed head 793 also passed the default 510-job
build, the native 739-job client build (six threads), and 15 client regressions.
