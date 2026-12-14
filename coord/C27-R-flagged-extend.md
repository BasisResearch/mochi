# C27-R-flagged-extend: nonlinear last-row staleness held the commit lane

Owner: codex-s4p2. Claim 1059; implementation developed against 1056, integrated from heads 1070 and 1075. Measurements and final gates below are completed before landing.

## Cause and the production evidence

Lead's journal observations: `flags table: extended` at 09:39:42, landing 1054, took 201,554 ms; at 09:45:49, landing 1055, took 191,515 ms. Flag counts were 175 → 176 → 177, concurrent requests eight, with other requests waiting 3–8 minutes. A single approved read-only root capture could not authenticate, so these production durations are lead-provided evidence, not measurements from the private copy.

There is no flag-count-triggered full-table rebuild in `Mochid.rowsFor`. A one-landing extension still calls `ResolveThin.extendRows` with the kept prefix. The expensive work is inside the **one new row**. When its dependency is not a linear main prefix, `ResolveThin.stale` falls back to `ResolveReach.staleMemo`. That function tests read/write overlap before rejecting the queried change itself and its causal ancestors. Its membership test linearly searches the candidate's writes, repeatedly constructing the list while testing the query's reads. The generated baseline C confirms `Change.writes` followed by `List.elem` inside each read-filter iteration, and that filter is called before the ID/causal guards. Thus even a zero-edit landing with hundreds of reads can traverse old, large write payloads before finding that the candidate was already seen.

Main metadata confirms the relevant out-of-line ancestry: 1054 depends on 1046, which has dependencies [1040,1041]; 1055 depends on 1028, whose dependency is 1017. The copy reproducer uses actual landing 787, dependency 782, 415 ordered reads and **zero edits**. Its base index 781 is nonlinear. A nearby linear control is landing 792, dependency 780, 416 reads.

`worker` delivers the request's answer before `rowsFor`, but extends the flags table and publishes the next generation before processing the next commit. The expensive extension consequently blocks later requests after its own client has already received an answer. Our prior replay harness stopped at the answer and missed this interval; the optional `--wait-flags` now waits for the exact appended log size to be stamped in the saved flags table and for its commit publication marker. The default replay behavior remains unchanged.

The earlier 10.93 s scheduling delay is separate: it was kernel runnable delay in a nice-10 private replay on a busy shared host, not a measured production pool or commit wait. Main's inherited `Mochid.lean` conflict was F1572905 from 1043 (`diag`), resolved by 1052 (`s4p0-switch-head`); it is not open now.

## Implementation and proofs

New `Mochi.Impl.Agent.StaleUnseen.memo` computes the original causal cache, checks candidate membership in main using a set, rejects self/seen candidates **before** evaluating their writes, and builds one write-key set for each remaining candidate. It filters the original reads, preserving their order and duplicates. Store order and duplicate change IDs are preserved too.

* `StaleUnseen.memo_eq`: unconditional equality to `ResolveReach.staleMemo` for arbitrary store, main and query.
* `StaleUnseen.memo_eq_unseen`: the compiler equality installing that exact implementation.

No well-formedness, unique-ID, canonical-path, acyclicity or linear-history assumption is added. The proof covers empty reads, duplicate reads/IDs, missing dependencies, cycles and arbitrary paths. `ResolveThin` imports the new module before its unchanged caller is compiled. Existing definitions and theorem statements remain unchanged. The daemon's planning, commit ordering, generation checks, pool and failure policy are unchanged; both the child's fallback and the parent's row extension reach the faster function.

The work is proportional to the existing causal-cache computation and store metadata, plus write-set construction and read checks only for unseen main candidates. Already-seen large payloads no longer dominate each new row. Native disassembly checks both the actual linked `ResolveThin.stale` caller and an independent baseline module which imports neither the optimization nor its caller.

## Copy measurements

Immutable input is the previously captured production prefix: objects SHA256 `3e4d79c06e6ead94498ab6d457a2c0124ffc297576c5464a54928cb09f3e4497`. Prefix 786 log SHA256 `27b0e89d6909ecff84d1004a5fa09d83bf220d426eb758a96fbcbd8a904d3b5c`. The reconstructed request preserves actual 787's agent, dependencies, ordered reads, edits and text bytes; only its intent is retagged. This is a reconstruction, not a claim to possess the original RPC. Request SHA256 `c4c39b9426ee7db043cc9bafe25ebf444570de96d2b1434dcc4204ccf4867e4a`.

Baseline native head 1056 (plus the verbatim missing-source recovery below) is frozen separately before importing the optimization. One own heavy job runs at a time, six Lean threads, identical input and launch settings, private loopback daemons only. The baseline's exact nonlinear extension window had 62.65 s sampled user CPU; its leading work was list equality/membership, `Change.writes` construction, reverse, allocation and string comparisons. CPU and all-thread scheduler counters accompany the later repeated measurements. An initial leader-thread-only scheduler counter is explicitly excluded from CPU/wait conclusions, since the work ran on a Lean worker thread.

| Measurement | Before | After |
| --- | ---: | ---: |
| Nonlinear 787, first/repeated extension | 73.573 / 68.404 s | 3.184 / 3.231 s |
| Repeated extension CPU | 60.89 s | 2.84 s |
| Repeated all-thread runnable wait | 7.242 s | 0.370 s |
| Linear 792 extension | 3.686 s | 3.180 s |
| Full replay request to answer | 92.117 s | 19.901 s |
| Parent `flags table: extended` | 95.368 s | **1.109 s** |
| Post-answer wait through saved flags/publication | 95.990 s | **1.816 s** |
| Parent peak VmHWM (whole replay, including boot) | 4,660,416 KiB / 4.445 GiB | 4,645,264 KiB / 4.430 GiB |

The extension journal's instantaneous end RSS is 4,348 → 4,525 MiB (starts 4,394 → 4,386 MiB); the table above reports the measured whole-replay parent high-water mark, not that endpoint. No resident-memory reduction is claimed.

All six row measurements print `mismatches 0`. Full replay is the same newly flagged 787, counts 129 → 130. Both receipts report the original expected `stale` result; this is not a clean landing falsely counted as success. The 17,139-byte reply, 126,591,306-byte objects file, 43,158-byte log and 850-byte flags table are **byte identical**, not just equal counts. The original-object verifier also reports `mismatches 0` on ordered reads and edits/texts.

The new implementation removes about 94 seconds from this copy's serial post-answer lane and 72 seconds from its planning child. Production's 191–202-second windows exercise this same nonlinear fallback; the expected improvement is removal of that payload-scan CPU term, bringing extension back toward its ordinary low-seconds cost. Exact production timing remains a deployment check, not a claimed measurement here. Copy boot varied 62.37 → 69.91 seconds under host contention; this is not a boot optimization.

[Machine-readable evidence](C27-R-flagged-extend-evidence.json) records hashes, CPU/wait counters, native cases, complete-byte comparisons, both flags journals and per-process peaks. Native baseline daemon SHA256 `2a85f441a2e7b63be6c4d8aded2906d4d8d4d2cc0c93f46695ba98f10d5d8f76`; candidate `65e6cf4d06c714e6d7fb1b09a9196b64c1c8bbb905ffd139c74d22ae9ed216e2`.

## Missing source recovered without changing its contents

Fresh 1056, 1065 and 1070 import `Mochi.Foot.CompactOnce` from `Mochid.lean` but do not contain that file. The native baseline failed with `no such file`; the main raw API returned `noFile`. Restore the exact 1,839-byte source from our landed 1048 checkout, SHA256 `f8469ff2347159eb39258a821d23a390d47e34b7660552591e25579155cd6f1b`. Its two existing equality proofs are checked again. This restores a lost imported module; no definition or statement is rewritten. Tracked separately as C31-R-compactonce-missing. The peer's conflicted C27-S4-P0 board item inherited at 1070 is untouched.

## Final gates and integration

All gates pass on fresh head **1075**, in addition to the full earlier run at 1070. Native `mochi`/`mochid`, default Lake build, independent whole-tree statement/spec audit, explicit standard-axiom checks, `no_sorry_text: 0`, TCB (80 entries, 98 files), board layout, four ordinary and four forced-hot integration suites, 20,160 memo comparisons and 196 extension comparisons all pass. The linked nonlinear caller uses the new memo; the independent native oracle still uses the old memo. The audit adds only the two new staleness equalities and the two recovered CompactOnce equalities: all existing statements, spec definitions and meanings are unchanged, with `meaning_exact: true` and no approved-change exceptions. No new trust entry, axiom, native decision, external implementation or old-definition rewrite is introduced.

The final runtime C for StaleUnseen and ResolveThin is byte identical to the measured native candidate. The original whole `Mochid.lean` is byte identical to fresh1075; the only change to its existing dependency ResolveThin is the one new import. The new head's other files are preserved. The recovered CompactOnce is still the exact landed1048 source. Linux daemon for the lead's deployment is `ws/s4-flags-land/spec/.lake/build/bin/mochid`; its hash and final audit are in the evidence JSON.
