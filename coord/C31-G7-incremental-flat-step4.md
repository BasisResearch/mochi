# Reusing positive live-chain certificates

Wiring correction (C31-G7-replay-entry): the daemon binaries measured
below still called the class-cache replay. The later chained substitutions
did not reach the rank/chain replay at these entry points. The pure equality
proofs, explicit native differential tests and raw mismatch-free copy results
remain valid; the small timing differences cannot be attributed to rank or
chain reuse. The direct entry-point fix is tracked separately.

P5's replay carries a checked positive chain certificate alongside the
published order, graph and rank caches. Exact candidate-array and incoming-map
checks, followed by a linear greedy sublist check of the new live ranks,
allow deletions to retain the positive chain result. Misses retain the old
batch computation. Fresh insertions still use that batch computation.

`segReachF_trans` proves transitivity through an intermediate rank.
`chainF_thin` proves that a rank-sorted sublist retains a positive chain;
`chainF_inc` records that this check reads incoming edges independently of
the dead-edge set. `ranksSub_eq` identifies the linear checker with Lean's
sublist relation. None requires store health or canonical operation IDs.

`cleanCachedChains_eq` preserves the entire previous `cleanCachedRanks`
result, including order, graph and rank memos. The new certificate's
self-invariant is established on every accepted update and on fallback.
The replay starts with empty caches and carries those invariants internally.
`bootChainsStep_eq`, `bootChainsGo_eq`, `bootChainsLinear_eq` and
`loadRowsChainsB_eq` identify the complete result with the old replay, for
both ancestor modes and every object/log byte sequence, including errors.
Compiler substitution uses those equality proofs. Existing definitions and
theorem statements are unchanged.

Source base1255 gates pass: native shipping1339 jobs/default618, exact9059
old theorems/173 spec definitions and meanings unchanged, standard axioms
only, no_sorry_text0, unchanged TCB91entries/110files, eleven loaded/mapped
runtime suites, and26255 native differential cases with mismatches0.
Private copies of small shell fixtures change only their root and reserved
port; original assertions and source fixtures are unchanged.

Same-base ABBA comparisons preserve the complete reply, headers, saved
flags and raw-store hashes in all eight runs, mismatches0. On full Cove16894,
first-use flags medians are125.164s control and123.004s candidate; complete
request medians135.232s and132.667s. On actual production1151, certifying
replay medians31.248s and30.802s; complete boot medians33.929s and34.351s.
The small replay gains are within the run variance: the first Cove pair was
slower and the reversed repeat was faster. No material whole-copy or
production boot improvement is claimed. This is a proven deletion reuse
step toward the full insertion certificate.

Maximum whole-oracle peaks are9,691,632KiB control /9,685,676KiB candidate
on Cove, and5,792,360/5,788,284KiB on production. These are loaded-mode
oracle measurements, not a mapped-memory or sub1GB claim. The boot bound
is unchanged. Both shared heavy-test locks were held for each serial copy
batch and released afterwards; live production was untouched.

The tested candidate is /tmp/flat-p5-chains1255-bin/mochid,
SHA2565fe0f60b2d3d5a83c792ae9f321d33c6454e5703f61e3ff0cda11494e4672c8b.
The same-base control is /tmp/flat-p5-chains-base1255-bin/mochid,
SHA256ddf34c1f845ffde30ac666365fa7f3caf13e43a9b4972fed4801c74dd6d89ca1.
Full run data, source fingerprints and gate artifacts are recorded in the
companion evidence JSON. No new trusted I/O is introduced.

This step does not change Gates's persisted historical flat-table format,
stamp or shell wiring. The complete per-landing producer for that table is
already landed in1255. The remaining insertion certificate and live-reference
work is private, unshipped work; the overall incremental task stays active
and the boot replay bound remains unchanged.
