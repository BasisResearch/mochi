# C27-S4-P0: bounded decoded cache and post-commit reads

Historical change797 evidence. The later default rollout and escape are documented in [C27-S4-P0-default.md](C27-S4-P0-default.md).

Owner codex-s4p3, 2026-12-13. This step starts from a real fresh head793
checkout (claim794), preserving790's complete dirty-tree repair guard and792's
refresh diagnostics. It keeps the daemon opt-in: serve --hot --footprint
--plan-pool 1, on a production copy for this trial.

The mapped reader materializes a shared decoded-object cache once: at most8
objects, prioritizing the first object then the largest, with a96MiB encoded
budget. Encoded size is not claimed as a heap bound. DecodedCache returns data
before constructing the lookup closure, avoiding compiler eta-expansion that
rebuilt a curried cache on each lookup. Every obj/op/ancestor/snapshot/text read
shares that reader. cachedDiskReads_eq and preparedStoreCached_eq are
unconditional equalities to the original readers, independent of cache choices.

Post-commit reads prime a requested file's op lookup before constructing the
extension closures. afterKeyReads_eq preserves StoreRd.after, including errors,
under the existing before-state Inv and Agrees premises; it does not demand a
new after-state invariant. mappedTextSorted_eq and preparedStoreText_eq hoist
ownerSorted out of every line lookup. opsCachedRepaired_sound and
opsCachedRepairedPrepared_sound assemble these changes with the current
RepairGate planner, preserving the current dirty-tree admission policy.

The final assembly assumes successful FState.loadB, FState.Inv,
RdTables.Written and TextIndexWritten, exactly the existing mapped-table and
text-index boundaries. Matched runs retain the v2 invariant boundary. The
mmap/file-byte correspondence and OS calls remain trusted shell operations.
All16 new theorems are kernel checked and use only propext, Classical.choice
and Quot.sound. No old theorem statement or Spec definition changes, and no
foreign primitive or axiom is added.

## Gates on the actual head793/794 source

Native nice6 build921jobs; final C-only re-link also passes. Full statement
comparison builds every Mochi module:7595 oldtheorems and173 Spec definitions
unchanged, meaning_exact=true,16 added theorems. Textgate0; TCB74entries/92files.
Four integration suites pass in both modes (seconds):

| Mode | Remote | Retry | Crash60 | Limits |
| --- | ---: | ---: | ---: | ---: |
| Default |1.965|0.598|8.217|17.993|
| Footprint |2.044|0.625|9.308|25.056|

The current dirty-tree HTTP test passes18 commands across loaded, mapped and
one-shot modes, mismatches0. It checks stale refusals, explicit repeated
refusals, real refresh then successful current-context repair, retained later
children and clean conflicts. The COW cap regression also passes; see
C27-R-childcap-cow.md. That narrow existing-C sampler correction is included
because unchanged main786 failed footprint limits' small-read keepalive.

## Final change797 measurements and copy trial

All four paired cases completed with the exact frozen797 binary. Cove:1281
comparisons, mismatches0; production-prefix773:1481 comparisons, mismatches0.
Both arms use fresh copies of the same immutable fixture, the same binary,
--hot --plan-pool 1 and the same frozen client. The existing harness compares
full workspace files, outputs, store objects/log and audit events (clock fields
normalized). Timings below exclude time waiting on the shared large-run lock.
The production-shaped snapshot is through773; this is not a capture of a later
live production head. The current client separately passes all integration gates.
The older benchmark client preserves the fixture's already tracked Python
bytecode, avoiding an unrelated client-version deletion in this daemon A/B.
Documentation was refreshed to799 before this update; concurrent write-lane
and Kraken edits are preserved. Their binary is not assigned these797 timings.

| Measurement | Cove loaded | Cove mapped | Production773 loaded | Production773 mapped |
| --- | ---: | ---: | ---: | ---: |
| Boot seconds | 69.886 | 99.1 | 48.054 | 100.711 |
| Parent RSS after boot, kB | 4384992 | 701320 | 4426120 | 635704 |
| Peak parent VmHWM, kB | 4767428 | 797208 | 4586200 | 727368 |
| Workspace new, seconds | 4.964 | 47.8 | 6.213 | 83.739 |
| Status before land, seconds | 8.992 | 43.359 | 6.121 | 81.169 |
| One README edit landed, seconds | 13.54 | 155.355 | 24.527 | 122.45 |
| Status after land, seconds | 9.181 | 62.829 | 5.231 | 103.588 |
| Final parent RSS, kB | 4581872 | 657120 | 4541816 | 681544 |

Linux kB here means1024bytes. Parent peak uses the maximum observed kernel
VmHWM from both per-response records and the200ms sampler, not only a ready
RSS reading. All mapped parent peaks are below1,000,000,000bytes. Request
latency remains slower than the loaded reference; no default switch is proposed.

| Sampled memory, kB | Cove mapped | Production773 mapped |
| --- | ---: | ---: |
| Largest read child VmHWM | 935624 | 2163472 |
| P4 compatibility land child VmHWM | 6206984 | 5726408 |
| Whole workflow aggregate PSS peak | 6258792 | 5751024 |

The mapped parent retains no loaded FState. P4 compatibility landing children
still reload the store, and wide production tree read children exceed1GB.
This step does not claim a sub1GB whole workflow or completion of P4. P0
remains active for those costs and read latency.

Frozen Linux binary for a production-copy trial:

`/data/home/kirancodes/Documents/code/mochi-ws/ws/s4p0-cap-note/.lake/p0-ready794/bin/mochid`

SHA256:`91e66f8bea121291477b623b519e7a12dc3210135d9d34577c6a6241d06ca4da`.

Use the existing copy serve arguments plus `--hot --footprint --plan-pool 1`.
The final raw reports, outputs, daemon logs, sampler records and frozen binaries
are retained under s4p0-cap-note/.lake/p0-ready794. Completed synthetic object
copies may be discarded to respect shared disk limits; original fixtures,
hashes, reports and reproducible harness remain. The machine-readable evidence
contains all gate results, all16 axiom reports, source/binary/fixture hashes,
full per-request reports and process/aggregate memory observations.
