# Mapped boot flags recovery

## Cause

The boot worker called `rowsFoot` before its first publication. A saved table was accepted for an exact landing count or extended by one row. `loadKept` also accepts a valid log prefix. A prefix more than one landing behind reached full recovery. `Agent.modeChange` supplies a common two-landing gap by appending content and mode changes in one batch.

Build 1855 uses the sequential `ForkFlags.cold` entry in its raw planning fork. That full historical check repeatedly asks the mapped reader for key writers. `writersLsm` rereads and decodes every pending writer-index delta object on each query. Historical read sets repeat many of these keys. An instrumented scratch producer finished its key traces and then remained in historical row production.

The lead observed an 888-second interval between machine and first publish for production PID 1972535. On the copied store, the deployed 1855 binary boots with an exact cache in 26.1 seconds. With the captured historical prefix at 1832, it remains before first publication at the 1,100-second diagnostic cutoff. Both canonical files remain byte-identical. The post-restart production capture has an exact table for 1856 landings. The stamp immediately before that production restart is unavailable to this account.

## Repair and proofs

`ColdWriterCache` builds ordered writer lists once from the existing compact metadata. `prepare_eq` proves equality of the entire resulting reader to the original reader. `RecoverRows` extends a certified prefix by the selected missing rows, retaining the complete cold checker as fallback. `extend_sound` and `recover_sound` establish the existing complete `TabOK` contract. These proofs use the existing loaded-state invariant, mapped-reader agreement and valid compact key cache. A reused flags prefix must equal the canonical table for that prefix.

The first publication takes the existing exact-cache or one-row paths and otherwise publishes with the existing planner fallback. Recovery starts after the listening socket and ready message. It uses the existing capped planning pool and child transport. Publication generations guard installation of the result. The conditional update has three kernel-checked lemmas, including snapshot preservation and an obsolete-generation identity. Flags-file writes use the existing rows mutex, and a newer persisted prefix takes precedence.

All ten new theorem reports use only `propext`, `Classical.choice` and `Quot.sound`. The statement gate reports exact meanings and zero existing theorem/specification deltas. The Lean compiler/runtime, atomic reference and mutex semantics, immutable mappings, fork isolation and filesystem/socket effects retain their existing trust responsibilities.

## Measurements and gates

On the same copied 1856 store, the after-ready build serves in 18.85 seconds with stale flags and 18.83 seconds with missing flags. Warmup finishes at 23.26 and 30.47 seconds from process start. Both saved tables match the captured exact reference byte for byte, and the canonical objects/log hashes remain unchanged. The preceding synchronous prototype, which includes writer sharing and prefix extension, takes 20.23 seconds with stale flags and 26.84 seconds with missing flags.

The Linux boot regression passes 16 checks. It stops only its own recovery child, verifies readiness and the checked-merge endpoint, and lands a newer change while warmup is paused. After resumption, the obsolete result is discarded and the newer saved flags match a full loaded reference. The deployed 1855 binary fails the readiness assertion on the same fixture.

The copied-store refresh from 1819 to 1856 succeeds with a sampled child-private peak of 1,457,196 KiB, about 1.39 GiB. The source and final workspace data, complete CLI JSON and persisted flags are retained in private evidence. Canonical objects/log bytes remain unchanged by the refresh. Runtime gates pass for the 43-check historical-prefix fixture, refresh-keeps, mapped table conflicts, resolve-race and loaded/mapped remote suites. The text gate finds zero prohibited proof tokens. The TCB inventory covers 103 entries and 134 files. The mandatory regression runner passes 33 fixtures and reproduces its one pre-existing expected text-gate failure, with zero unexpected failures. The final head 1857 source build passes for all 1,032 modules and both native binaries. It retains exact meanings across 11,403 existing theorem statements and 173 specification definitions, with zero deltas. All 1,081 declared read paths match the staged workspace source.

## Production observations

K8f records the confirmed 1855 deployment and copied-store refresh result. Post-deploy production refresh-refusal counts, workspace names and RSS fields remain pending journal access. The SSH account cannot read the system journal, passwordless sudo journalctl is denied and root SSH is denied. The lead has been asked for journal-readable access or the relevant entries. The production store was accessed through read-only file copies for this investigation.

The final head build uses the repository build stamp. With all 15 copied input files restored to their captured bytes, its stale-cache and missing-cache boots both serve in 14.43 seconds. Warmup finishes at 18.63 and 24.64 seconds from process start. Both recovered tables are byte-identical to the captured reference, and canonical objects/log hashes are unchanged. These are scratch-daemon measurements on the copied production store.
