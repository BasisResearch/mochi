# C27-R-boot727: array boot and replay

Owner: codex-s4p2. Delivered after tree guard732, refreshed from736 to head746 before landing. Full measurements are in [C27-R-boot727-evidence.json](C27-R-boot727-evidence.json).

The slowdown is reproducible from history growth with identical loader code. The checked production prefixes704 and727 load in20.403 and43.876seconds and retain1.80 and4.25GiB respectively. Objects grow from67,841,617 to121,642,656bytes. The whole-tree rebuilds705 and711 contribute25,545,835 and25,805,070bytes. They also contribute39,871,038 of the47,491,045 expanded tree-past list cells retained at727. These counts sum stored list lengths; they do not count distinct heap nodes. `FState.submitF` records `ancTree ++ earlierOps` for each tree operation, so repeated rebuilds retain both earlier and recreated inode history. This is a data-dependent regression; the test holds loader code constant.

The legacy boot path additionally converts the whole objects file into a byte list and back to an array, and replay converts each object payload into a list for decoding. The fix uses existing proved array codecs throughout these two paths. It reduces allocation and CPU without changing replay state or recovery decisions. It does not eliminate the expanded history state.

## Measurement

All replay and boot tests ran on private local copies on aws-dev. A Mochi clone supplied records through731; a native diagnostic verified frames and monotonic IDs, then cut exact raw prefixes. No replay was sent to production. The single approved root SSH read-only capture failed authentication before the script ran. There is no captured box journal in this report.

All full-daemon A/B runs below use the identical727 prefix: objects SHA256 `baa9f29996186c003cb332c11657ed104dcd598e3d82b91aa49ab794698def5d`, log SHA256 `75f7d40c85a3328e05ebb01a05a1ac615bb7a684025ac0f170d7f3bd807b515c`. Each run starts its own loopback daemon with `--hot --plan-pool 8`, sends no requests, records monotonic time and Linux RSS/HWM, then stops only that daemon. Store hashes remain unchanged. Runs were sequential, with the first four alternating baseline and decoder-only binaries, followed by another baseline and the two combined runs.

| Code on base736 | Boot seconds | Peak process GiB | Idle parent GiB |
| --- | --- | --- | --- |
| Baseline |57.015,61.268,54.724|7.87–7.90|4.14–4.16|
| Array object decoder only |49.876,49.066|7.84|4.11–4.12|
| Array decoder and clean-array boot |36.098,34.176|4.24|4.11|

The combined fix saves35–44% of boot time and about46% of peak process memory on this copy. These are measurements on a shared host, not production deployment timings. Production timing must be measured after deployment; neither the copy timing nor its ratio is a production guarantee.

The remaining steady parent is about4.1GiB; this fix does not add planning slots or meet the under1GB goal. Existing P8 `bootScan` alone scans the same727 prefix in7.098seconds at419,312KiB RSS. That is a scan-only result, not a complete daemon or mapped-table result. C27-S4-P0 owns the state-free boot/request integration needed to replace the large legacy parent. Pool sizing, admission and request routing are unchanged here.

## Implementation and proof

`Mochi/Impl/Fast/ReplayB.lean` adds `FObjs.getCObjB` and `FState.replayCObjB`. Their equality proofs preserve the complete old replay, including missing/undecodable-object and duplicate-change errors and log updates. `FState.replay_eq_CObjB` installs the equality as a compiler simplification. `LoadB.lean` gains only the import needed when its existing loader is compiled; its declarations are unchanged.

`Mochi/Remote/BootArrays.lean` adds the equivalent array snapshot and clean-boot continuation. The fast path requires both files to validate and the dirty-file read to return `enoent`. Otherwise it declines and the shell resumes the original recovery machine. The pure proof relates the selected state to the old dirty-read continuation and recovered observation.

The eight new lemmas are:

* `Mochi.Impl.Fast.FObjs.getCObjB_eq`
* `Mochi.Impl.Fast.FState.replayCObjB_eq`
* `Mochi.Impl.Fast.FState.replay_eq_CObjB`
* `Mochi.Remote.SnapT.bootArrays_eq`
* `Mochi.Remote.fastBootArrays_eq`
* `Mochi.Remote.fastBootArrays_sound`
* `Mochi.Remote.fastBootArrays_follows`
* `Mochi.Remote.fastBootArrays_dirty`

Each uses only `propext`, `Classical.choice`, and `Quot.sound`. There are no new axioms, admitted proofs, native decision procedures or foreign implementations. Existing theorem statements and Spec definitions are unchanged.

The shell reads the same objects/log files as arrays while holding the existing store lock, calls the proved selector, and starts the unchanged worker at that state or at the original `dInitT`. It now reports elapsed monotonic boot time. Existing filesystem behavior, byte consistency under the lock and shell wiring remain trusted; this is documented in TCB.md. The IO wiring is not a new logical axiom or a claimed formal proof of POSIX. Existing `poolFor`, `limitsForPool`, `limitsOf`, `worker`, `attemptIn`, `stepWith`, `planHere`, and `publishPub` are unchanged, as is the deployed tree guard732.

## Validation and delivery

The native targets `mochi`, `mochid`, `mogi`, and `leanfacts`, plus the default build, pass with six Lean threads. The statement gate preserves all7,066 baseline theorem statements and173 Spec definitions. The eight axiom audits report only the standard three; `no_sorry_text` reports0 and the TCB file gate reports74entries/91files.

Nine runtime suites pass: agent workflow, fields land, board land, daemon and one-shot remote tests, typed field resolve, limits, and both default60-edit crash suites. The daemon crash run checks65attempts and9kills; one-shot checks166attempts,108kills and9idempotent retries. Every acknowledged landing remains present exactly once.

Four extra recovery controls compare baseline and combined code with a dirty marker and a torn objects tail. All restore the clean seed and remove the marker; the final binary takes the protocol recovery path. Both HTTP modes pass the small tree-guard probes:16commands,0mismatches. A normal landing on the727 production copy passes all four checks with0mismatches, advances the log and workspace and leaves clean flags; server time25.039seconds. Its maximum individual process RSS, including the planner child, is4,772,888KiB. The sampled sum of descendant RSS double-counts shared pages and is not a physical-memory peak.

The refresh to746 changed other owners' dependencies. The final rebuilt binary passes the same fourteen gate steps, including all nine runtime suites and both60-edit crash tests; the trace package also rebuilds successfully. Its repeated gates/replay are recorded separately in the JSON evidence; the frozen base736 A/B above remains the controlled comparison. The final746 binary boots the same727 prefix in43.341seconds in the no-request probe (4.24GiB peak, unchanged hashes), and33.946seconds in the normal-landing replay. The latter passes all four checks with0mismatches and clean flags:25.101seconds client land time,22.866seconds server time,22.675seconds planning; maximum individual process RSS4,762,768KiB. This variation is recorded rather than folded into the controlled736 A/B range. Only this task's board row is edited, with216 other rows byte-identical to the refreshed board.

Box-native Linux binary for lead deployment:

`/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-boot727/mochid.boot-fixed-746`

SHA256: `e8e375b9e5c8a91912db557343fc627babe7f010d565667853c6cca3f286c691`.

The frozen combined base736 binary is `.worker/c27-boot727/mochid.boot-fixed`, SHA256 `fd7b2ad28df3ef6de34c95293dcbd86f65b0db70050e63887471b327e5bc56c7`. Baseline SHA256 is `a3df0adcdcd2b0ebcbc8a0ee6b43cea7ff04f6fff29693a190f45b7332f5adcf`. Reproduction tools are in `tools/diag/c27-boot727/`; inputs are private stores, never production.

The stronger dirty-base rule for705 is a separate proposal awaiting lead review. This boot change adds no new acceptance gate and rewrites no historical objects or WAL.
