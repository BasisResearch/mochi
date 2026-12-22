# Mapped land and checkout on the private Kensa replica

The baseline is the macOS 2003 client and mapped daemon. The candidate
includes the HOME alias fix at 2004. Both run on the same MacBook Pro.
The timings below cover loopback requests to private copies. They exclude
boot. They cannot estimate production queueing or Linux memory enforcement.
The paired measurements preceded the refresh to 2005. After that refresh
the daemon binary was byte-identical. The rebuilt CLI includes 2005's
telemetry changes. The combined build passed the CLI diagnostics,
six-head and flat publication tests and mapped remote suite.

## Sustained two-file edits

One daemon served the seed land at 476 and four consecutive numbered lands.
Each appended one line to each of README.md and PLAN.md. Each command had
a different intent. All five receipts, final user files, modes, bases, and
framed object and log bytes matched.

| Post-seed metric | 2003 | Candidate |
| --- | ---: | ---: |
| Median plan, ms | 22,012 | 3,315 |
| Slowest plan, ms | 22,571 | 3,750 |
| Median client elapsed, ms | 26,975 | 7,085 |
| Slowest client elapsed, ms | 27,405 | 7,892 |
| Peak child RSS over the five commands, MiB | 2,109 | 2,056 |
| Peak concurrent daemon and child RSS, MiB | 3,415 | 3,509 |

In an intermediate build, 320 of 551 sampled planner stacks were in
a list lookup on a prior submit. Every text read passed through that list.
The median of four post-seed plans was still 14,624.5 ms. The final daemon
captures one `TextIndex` per nonempty append. The bound uses the minimum
of the actual IDs and the previous next ID. IDs below that bound skip the table.
A lazy map answers the rest. The generated C constructs the index in
`AfterLookup.submitted` before it closes over the reader. This matters
because a function returning a function can otherwise repeat the scan.

## Paired replays

Each case starts a hot mapped daemon with two planning slots, a 180 s
planning limit and a configured 7,500 MiB child limit. Wait three seconds
after readiness. Use the same private object and log bytes, flat cache and
workspace files in each pair. The sample count is three pairs per case.
Entries show baseline → candidate. The tail is the largest observation.
Host load varied and these samples do not establish a production percentile.

| Case | Median wall ms | Max wall ms | Median plan ms | Median publish ms |
| --- | ---: | ---: | ---: | ---: |
| Fresh | 13,752 → 11,769 | 23,380 → 12,123 | 8,128 → 5,745 | 221 → 219 |
| Stale | 20,546 → 12,670 | 27,175 → 14,588 | 12,544 → 7,263 | 2,618 → 342 |
| Board | 32,394 → 26,007 | 55,412 → 28,303 | 21,344 → 19,771 | 2,369 → 259 |
| Single head | 18,330 → 3,599 | 19,867 → 5,202 | 1,230 → 935 | none |
| Three heads | 28,716 → 7,613 | 37,615 → 9,474 | 10,807 → 3,865 | 2,264 → 211 |

| Case | Median peak client MiB | Median peak child MiB | Median peak parent + child MiB |
| --- | ---: | ---: | ---: |
| Fresh | 399 → 400 | 2,144 → 2,103 | 3,545 → 3,434 |
| Stale | 402 → 402 | 1,892 → 1,849 | 2,963 → 3,247 |
| Board | 4,925 → 398 | 1,895 → 1,798 | 3,299 → 2,839 |
| Single head | 5,014 → 553 | 1,148 → 1,062 | 2,494 → 2,383 |
| Three heads | 5,211 → 559 | 5,372 → 1,654 | 5,632 → 2,976 |

The reader at 476 has a single head. Fresh and stale both add the same
one-line file, from 476 and 453 respectively. The board starts at 429
with the incident's four edits against the three heads at 438. It must
return exit 3, commit exactly one change and name all four conflicting
files. A head checkout at 438 must append the merge at 439, report those
same conflicts, and materialize the same files. At 476 it must append
nothing. Compare stdout bytes, exit, durability, change number, workspace
tree including symlinks and executable bits, base, reads, modes, object
and log digests, and frame counts. Exclude local timestamps, remote
identities, and speculative status caches. Every pair passed.

The client peak is the maximum RSS reported by macOS time. Daemon samples
use the parent and all direct children every 100 ms while serving the
request. Summed RSS can count shared pages twice. The Linux private-memory
guard is unchanged. An independent watchdog stops a private replay at
9,900 MiB of summed daemon RSS. No guard fired on the reported pairs.

A separate lost-reply pair replayed the board overlay immediately after
its first submission. The retry took 42,590 → 41,944 ms. Both returned the original
receipt and exit 3. Both logged zero durable writes and kept 439 objects
and 878 records. The peak child RSS over the two calls was
5,614 → 5,935 MiB. This remains a high-memory path.
A duplicate after another writer advances the log can still require the
older full compatibility path.

## What the proofs cover

* `AfterLookup.textReader_eq` covers arbitrary ID order and duplicates.
  `probes_old` gives zero probes into this change below the bound.
  `probes_bound` bounds probes of this change by the request count.
  Neither bounds the length of the chain of older readers.
* `MappedLand.prepared_eq` completes missing metadata inside a land attempt
  and returns the reference guarded plan under the existing snapshot and
  cache invariants. `PreviewKeys.result_eq` uses cached ancestor tree IDs.
  `zero_misses` gives zero ancestor object lookups on complete hits.
  `LandDropKeys.land_eq` uses compact history for dropped-file reports.
* `BranchPreview.advance_eq` certifies reuse from a unique parent even
  across intervening lands. `measured_eq` counts the rows needing the
  original reader. A merge does not receive a single-parent certificate.
* `PublicationRows.advance_eq` and `produce_eq` keep the canonical rows
  and packet. Try direct, fork and chain certificates before building the
  label index. `Work.rows_work` counts one label step per main change for
  each dictionary hit and one full read per reuse miss. A saved negative
  answer is distinct from a missing entry. These counts exclude the cost
  inside each step and the underlying tree reads.
* `ReplayObjects.prepare_eq` shares the validated object stream across
  different log prefixes, including the existing errors. The retry still
  performs the real prior-landing test. `CheckoutMergePacked.packet_eq`
  proves equality of the encoded child packet including its batch.
  `decode_eq` recovers the full plan.
* CLI dispatch expands packed writes only for commands using the list
  representation. The dispatch lemmas cover the same IO actions.
  `Cas.blobName_eq` preserves blob names. A checkout response over 128 MiB
  skips an optional status dictionary prefetch. This size heuristic can
  miss a useful prefetch. Later status still has its uncached route.

## Regression checks

Build `mochi` and `mochid` in `spec`. From the workspace root run
`python3 tools/remote/land_heads_test.py` and
`python3 tools/remote/flat_publish_test.py`. The former compares six-head
publication to a cold rebuild and checks lost replies both before and after
the merge. The latter checks mode companions, historical reuse, restart
and damaged caches. Run `tools/remote/perf/land-bench.py` with the client,
both daemons, a new private output directory and `--combined --mixed`.
The benchmark checks serial receipts, growth, restart bytes and mode bits.

An isolated two-file seed containing the 2003 versions of `spec/Main.lean`
and `tools/remote/auto_release_test.sh` accepted the actual 2004 edits.
The two daemons and the in-process fallback produced the same receipt and
store. A 1 ms planning limit refused the land with no durable writes and
no base change. This exercises the patch in isolation. It does not recreate
the live server's history or the queue at request 475.

The patch changes no log format, workspace protocol, commit order or
durability settings. The new metadata and text indexes are process-local.
The flat rows still use the existing persistent format.
A separate six-head check reopened each version's store with the other
daemon, observed reuse of the persisted flat rows, compared all checkout
files and executable bits, and verified that neither reopening appended.
