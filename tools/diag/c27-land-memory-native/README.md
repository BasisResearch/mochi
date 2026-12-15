# Native landing memory controls

`Mochi.Foot.NativeThin.tryLand_eq` proves full `Option (List Action)` equality
to `UntouchedRd.tryLand`, for every input, reader and key cache. It introduces
no invariant or cache-validity assumption. `report_eq` relates the new report to
the original report after thinning; `reply_thin` and the concrete `callback_thin`
prove that this landing callback cannot inspect operation pasts. All acceptance,
retry, tree, hash, append-byte and reply checks remain in the computation.

The mapped route formerly called `ReportRd.changeKeysRead`, which expands every
operation's past before reporting. A key with k operations constructs k(k-1)/2
prior-operation IDs, plus inherited pasts. A bounded native trace on the Cove
16894 copy with a reconstructed 1,223-total-file request measured private memory
from 2,132,968 to 7,263,980 KiB inside that expansion, before reply construction.
The new route constructs `Thin.expandT` directly. Its mapped reply also uses
the existing loaded-path declaration indexing algorithm: hashed membership for
touched/written IDs, array declaration access, order-preserving deduplication.
`declReadsIndexed_eq`, `replyIndexed_eq` and `replyDirect_eq` retain complete
read and reply equality. An independent native 15,000-line control returned
identical 15,000 reads in 6,026 ms original versus 145 ms indexed (single shared-host
observation). The complete old reply body stays as a separate native oracle. Generic report/callback APIs
are retained; only the native untouched-landing entry has a compiler equality.

`LandDropsShared` streams compact historical metadata once per reply and keeps
one latest-main ancestor query shared across removed files. Other ancestor
queries retain their local lifetime. `LandSpanShared` groups the current
change's edits once across requested spans, retaining the historical per-file
lifetime. `LandAppendCert` evaluates the reply before constructing the encoded
prefix and proves its cheap append certificate equal to the old byte comparison,
including callbacks that append additional object/log bytes.
`ReportFlagsThin.report_eq` preserves the complete flags/witness report while
avoiding the same past expansion on the post-plan parent call. The already
trusted `Mochid.rowsFoot` shell calls that projection. There are 42 engine
lemmas, audited by `Axioms.lean`, with standard axioms only.

The fixtures are representative controls, not itemsc's unrecovered Framework
request. The 1,223-file source set has 15,146,229 bytes and 301,269 lines.
Counts mean total workspace files, not added files. Each request supplies the
whole workspace; omitted base paths are removed. The 100/500 controls take source prefixes;
the 3,000 control adds 1,777 unique 100-line files. Generation verifies native
request decode/encode canonicality. The bases are production 1180 and Cove
16894, or Cove 16896 when explicitly supplied as the optional generator argument.
The latter is a previous legitimate copy with two additional controlled lands
and an unmodified matching saved flags table. The original 16894 source is not
silently relabelled or given a forged cache. Frozen source and canonical-store manifests remain under the local
`.worker/c27-land-memory/` directory; no production store is modified.

From this directory:

```sh
nice env LEAN_NUM_THREADS=6 lake build native_land_memory_check native_land_drops_check native_land_span_check native_land_append_check native_land_delta_check native_report_flags_check
.lake/build/bin/native_land_memory_check
.lake/build/bin/native_land_drops_check
.lake/build/bin/native_land_span_check
.lake/build/bin/native_land_append_check
.lake/build/bin/native_report_flags_check
```

The checker retains the old `UntouchedRd.acts` under a distinct name, rather
than calling the compiler-rewritten entry on both sides. It compares complete
actions across valid and malformed readers/caches, missing bases, both reply
formats and empty/nonempty read sets. Expected: 480 comparisons, 0 mismatches.
The other differential checks add 2,432 dropped-file, 432 span and 40 append
certificate comparisons, including invalid readers, exhausted reachability
fallback, repeated IDs and malformed appends: 3,384 comparisons. The flags projection adds 576 complete-report comparisons
(60 reports and 516 errors), for 3,960 total, zero mismatches.

From `spec/`, generate requests with:

```sh
nice env LEAN_NUM_THREADS=1 lake env lean --run ../tools/diag/c27-land-memory-native/Generate.lean SOURCE.request.bin NEW_REQUEST_DIRECTORY
```

From the repository root, measure one corpus at a time:

```sh
python3 tools/diag/c27-land-memory-native/measure.py BIN/mochid PRIVATE_SEED REQUEST_DIRECTORY NEW_OUTPUT --corpus cove --flags PRIVATE_SEED/.mochi-flags
```

`replay.py` clones only objects/log into a new private store, binds loopback,
selects `--footprint --hot`, runs one planner child and records hashes, receipts,
journal, parent/child birth identities, RSS HWM and 250-ms private-memory samples.
Private means `Private_Clean + Private_Dirty`; samples are lower bounds on the
instantaneous peak. RSS includes shared pages. Never add parent and child RSS.
The 100/500/1,223 controls use the unchanged 3,222-MiB target; the 3,000 control
uses an explicit diagnostic 8,192-MiB limit to measure its completed peak.
A refusal is verified to leave objects/log byte-for-byte unchanged. All replays
are serial. Shared-host and debugger times are observations, not latency promises.
The daemon's cap, pool sizing, provenance and fork/pipe/WAL shell are unchanged.

By default `measure.py` stops only its own private daemon after the child plan
has returned and both append files have stopped growing. It then checks the
unchanged prefixes literally and validates the complete appended batch with
the official native frame/object decoders and hash function: one object,
matching submit hash and landing ID, exactly two log records. It records
`planner_completed` and `canonical_batch_verified`; it does **not** record an
HTTP acknowledgement or claim successful post-plan publication. This avoids
attributing a separate slow parent publication to child planning memory.
Use `--wait-publication` for an ordinary complete RPC. `replay.py` itself
retains ordinary RPC behavior unless `--stop-after-planned-batch` is explicit.

`--publication-grace-s 90` permits an ordinary reply for up to 90 seconds after
the batch append before deliberately stopping the private copy. If the reply
arrives, its actual HTTP result is retained; timeout/termination is never
converted into a successful receipt.

For explicit loaded-mode measurements of the same total-file requests, add
`--loaded`. These always wait for an ordinary HTTP acknowledgement; the
planned-batch stop policy is mapped-only. Results distinguish receiving an
HTTP response (`api_reply_received`) from an acknowledged landing
(`api_landing_acknowledged`); a refusal may return a response without landing.
