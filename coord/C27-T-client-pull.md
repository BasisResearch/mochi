# C27-T: full-history pull and clone client footprint

The HTTP 413 and the 20–28 GiB client peaks are separate client problems.
Change 720 optimized the daemon's pull answer, not the client's boot,
response decoding, validation or commit path.

The original request is `pullReq objects log`: the entire local log is in
the POST body. Cove's 929,554-byte log produces a 929,597-byte request to
`/api/v1/read`, whose unchanged body cap is 65,536 bytes. The client spends
about 100 seconds allocating/checking the store before the server rejects
that body. Clone sends an empty log, so avoids 413, but still expands the
received store into lists and a loaded `FState` before reframing its batch.
This corrects the earlier scoreboard label “known hashes”: the request carries the raw log.
The 731 baseline measured 20,503,844 KiB for no-op pull and 29,621,516 KiB
for full clone.

The client now sends the existing pull request with an **empty log**, a
41-byte body for Cove (37 bytes for clone). The existing daemon returns the
object suffix and its full log. The client checks its exact local log against
that full log before exposing any suffix to the append path. Object prefix
length/hash checks stay on the server, as before. No log-hash injectivity
assumption, new endpoint, wire version, server code or larger limit is needed.
This works with the already deployed server after the client is upgraded.

Boot, recovery, response decoding, unchanged-store checks and writes keep
bytes in arrays. Validation calls the existing proved `Foot.bootScan`
without constructing an operation environment, ancestor sets or snapshots.
Frame validation consumes one payload at a time. Accepted batches retain the
original framed arrays, with erased proofs of canonicality; appending them
requires no full payload list or second encoding of the objects file.

The proof chain is unconditional:

- `PullClientB.answer_eq_empty` identifies the existing server's empty-log answer.
- `PullClientB.exchange_eq` recovers exactly `Remote.pullReply`, including divergence refusal.
- `PullClientB.checkLoad_eq` preserves every load success/error through `Foot.bootScan_sim`.
- `PullClientB.apply_eq`, `make_eq`, `makeChecked_eq` and `exchange_apply_eq` preserve the original checked batch, messages and unchanged-store guard.
- `Fast.validStream_eq` preserves the exact canonical-frame verdict, including noncanonical encodings and torn tails.
- `Crash.ArrayWal.nextB_eq` preserves every original WAL call, continuation, input and observation, including recovery and failed writes.
- `Crash.ArrayWal.runB_refines` maps array executions to the existing `Crash.Run`; the original execution/crash theorems remain applicable.

These theorems use only `propext`, `Classical.choice` and `Quot.sound`.
There are no new axioms, changed existing theorem statements/spec definitions,
or new external primitives. The shell still assumes the existing filesystem,
lock, compiler/runtime, read, retry, write and fsync contracts in `docs/TCB.md`.

Measured on the same immutable 16,894-change Cove fixture as the scoreboard,
with a real private loopback daemon rebuilt from unmodified published 759
source, `--hot` and default limits. The exact box ELF remains unavailable.
The final client application sources were built after refresh 773; real
refresh 774 changed machine proofs and TCB documentation. The executable and
application-file SHA256 identities are in [the results](C27-T-client-pull-results.json).
Two complete transfer runs both print `mismatches 0`, with exact objects/log
SHA256 after clone, no-op pull and a one-change pull, and unchanged input seed.
Only one Cove test ran at a time under the shared heavy-test lock, at nice 10.

| Operation | Maximum client peak KiB (two runs) | Peak bytes | Later run wall s |
| --- | ---: | ---: | ---: |
| Full clone | 907,276 | 929,050,624 | 28.950625 |
| No-op pull | 690,156 | 706,719,744 | 29.501066 |
| One-change pull | 795,196 | 814,280,704 | 48.173172 |

Every observed client peak is below 1,000,000,000 bytes. These are GNU-time
kernel peaks, separate from the unchanged legacy daemon's memory. The first
run overlapped an unrelated cold statement-audit computation; its wall times
remain in the JSON and are not used to claim a speedup. The later run had no
concurrent build/audit started by this worker. This remains a shared host.
The full dogfooding bar is still unmet: these operations still exceed Git's
latency, and the legacy daemon still retains its loaded state.

Validation: native client build 737 jobs and default `nice lake build` 509 jobs,
six Lean threads; 20 passing regressions; `tools/no_sorry_text.py` reports 0;
TCB checker 74 entries/92 files; Ruff check/format pass. Regressions include a
valid 1,500-change log over 64 KiB, no-op/delta/clone, divergent object/log prefixes,
malformed/torn records, duplicate changes, dirty and noncanonical recovery,
unchanged-store protection, clone cleanup and upgrade replies.

The source-preservation check is the authoritative Mochi workspace diff at
actual base 774: **zero existing files under `spec/Mochi` changed or removed**;
all four feature modules are additions. Thus every existing core theorem and
spec-definition byte is preserved. The generic whole-tree statement script
was cancelled because it executes the untouched `Search.Check` 300-case
brute-force test; it is not claimed as a passing catalog audit. All new
modules and capstone proofs were independently kernel checked as part of the
successful client build. No protected statement or definition was edited.

The [five requested 759 rows](C27-T-scoreboard-759.md) were measured separately
using the unmodified 759 client as well as daemon. Once this change is
published, clients must upgrade to obtain the fix; no server protocol change
is required.
