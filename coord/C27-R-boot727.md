# C27-R-boot727: array boot and replay

Owner: codex-s4p2. Landed as754 after tree guard732 and deployed in759. The documentation/stale-flag resolution is prepared from actual merged head768; its Lean sources are byte-identical to fully gated762, preserving P0 and the later report-path changes. Full measurements are in [C27-R-boot727-evidence.json](C27-R-boot727-evidence.json).

The slowdown is reproducible from history growth with identical loader code. The checked production prefixes704 and727 load in20.403 and43.876seconds and retain1.80 and4.25GiB respectively. Objects grow from67,841,617 to121,642,656bytes. The whole-tree rebuilds705 and711 contribute25,545,835 and25,805,070bytes. They also contribute39,871,038 of the47,491,045 expanded tree-past list cells retained at727. These counts sum stored list lengths; they do not count distinct heap nodes. `FState.submitF` records `ancTree ++ earlierOps` for each tree operation, so repeated rebuilds retain both earlier and recreated inode history. This is a data-dependent regression; the test holds loader code constant.

The legacy boot path additionally converts the whole objects file into a byte list and back to an array, and replay converts each object payload into a list for decoding. The fix uses existing proved array codecs throughout these two paths. It reduces allocation and CPU without changing replay state or recovery decisions. It does not eliminate the expanded history state.

## Measurement

All replay and boot tests ran on private local copies on aws-dev. Mochi clones supplied records through731 and then759; a native diagnostic verified frames and monotonic IDs, then cut exact raw prefixes. No replay was sent to production. The root SSH read-only batch could not run: the default client first rejected the system SSH configuration permissions; bypassing that configuration and selecting the configured key explicitly still returned public-key authentication failure. No box journal, executable hash, cgroup or runtime switches were independently captured. Production figures below are the lead's observations, not a claimed successful capture.

All full-daemon A/B runs below use the identical727 prefix: objects SHA256 `baa9f29996186c003cb332c11657ed104dcd598e3d82b91aa49ab794698def5d`, log SHA256 `75f7d40c85a3328e05ebb01a05a1ac615bb7a684025ac0f170d7f3bd807b515c`. Each run starts its own loopback daemon with `--hot --plan-pool 8`, sends no requests, records monotonic time and Linux RSS/HWM, then stops only that daemon. Store hashes remain unchanged. Runs were sequential, with the first four alternating baseline and decoder-only binaries, followed by another baseline and the two combined runs.

| Code on base736 | Boot seconds | Peak process GiB | Idle parent GiB |
| --- | --- | --- | --- |
| Baseline |57.015,61.268,54.724|7.87–7.90|4.14–4.16|
| Array object decoder only |49.876,49.066|7.84|4.11–4.12|
| Array decoder and clean-array boot |36.098,34.176|4.24|4.11|

The combined fix saves35–44% of boot time and about46% of peak process memory on this copy. These are measurements on a shared host, not production deployment timings. Production timing must be measured after deployment; neither the copy timing nor its ratio is a production guarantee.

The remaining steady parent is about4.1GiB; this fix does not add planning slots or meet the under1GB goal. Existing P8 `bootScan` alone scans the same727 prefix in7.098seconds at419,312KiB RSS. That is a scan-only result, not a complete daemon or mapped-table result. C27-S4-P0 owns the state-free boot/request integration needed to replace the large legacy parent. Pool sizing, admission and request routing are unchanged here.

## Comparison with deployed759

754 targets boot CPU and transient peak allocation. It does **not** replace the large resident `FState`. The original controlled table already shows that steady parent RSS stays near4.1GiB. Peak memory during boot and parent memory at ready are different measurements; the ready line's `MB` divides bytes by1,048,576, so its units are MiB.

To remove the history mismatch, a new clone was cut at759: objects124,039,145bytes, SHA256 `33d620faffb71ed7dac3de8964802a6dd343de22d86e1c38fba012a66969201b`; log41,618bytes, SHA256 `a6b067b4e8080ecfe4c28f0ec49401e16f47d94ab9eccc6f0cc02a2f7c4bf769`. The earlier727 input was121,642,656bytes. Both runs below use the same759 bytes and source from759, including P0 and ReportPaths. The baseline removes only the five array-boot shell hunks and the ReplayB import, retaining every other Lean file byte-for-byte. It is a private benchmark workspace and will never be landed.

|759 code and input, aws-dev|External boot seconds|Parent at ready MiB|Peak process MiB|
|---|---:|---:|---:|
|754 removed|77.910|4,350.0|8,251.0|
|754 included|54.348|4,289.7|4,428.6|

Both sequential no-request runs use `--hot --plan-pool 8`, finish with `mismatches 0`, and preserve both input hashes. On identical759 inputs the fix saves30.2% of boot time and46.3% of transient peak, but only60.4MiB of steady parent RSS. This is not an under1GB result.

A further no-request run uses automatic pool sizing so its ready line directly exposes the same parent field as production:

```
boot 56177 ms; pool 10 (sized: 32 cpus from /proc/cpuinfo,
46498 MB from MemAvailable, parent 4271 MB,
80% of it for planning, 3222 MB per child)
```

The external clock reads56.223seconds; sampled RSS at ready is4,273.1MiB and process peak4,412.0MiB. This run also preserves hashes and reports `mismatches 0`. The auto-sized and forced-pool runs differ slightly in RSS, but neither launches a planner child: no requests are sent.

The lead reports production759 at07:11ET:33,177ms and4,309MiB parent, against745's39,620ms and4,323MiB. The matched copy's4,290MiB parent is within20MiB of production; the auto-sizing line is within38MiB. Thus production agrees with the copy's large **steady** parent. The old4.24GiB figure described a **boot peak on727**, not a promise of a small steady parent. The production steady reduction is14MiB and does not add planning slots.

Wall times are not a cross-host A/B: aws-dev is a different shared host, the private probe copies only raw objects/log, and the production binary, switches, caches and memory budget remain unverified because SSH authentication failed. In addition,745 counted20ms wait iterations, while754 reports actual monotonic elapsed boot time. The new copy A/B instead uses one external monotonic clock for both versions. Do not infer a precise production speed-up ratio from the two ready counters.

The remaining memory cause is the expanded legacy history described above, rather than the transient byte-list conversions removed by754. The P0 state-free daemon landed749 as an opt-in (`--footprint` or `MOCHID_FOOTPRINT=1`); enabling it and validating its fallback/request costs is P0's separate work. This comparison changes no production setting and makes no claim that the opt-in path is enabled on the box.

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

The matching759 Linux binary used above is:

`/data/home/kirancodes/Documents/code/mochi-ws/.worker/c27-boot727/mochid.boot-fixed-759`

SHA256: `0f1a3eedf7c19d7cd79efaa8d173073d7a7f4024e2adb65148a9a5e235283f47`.

The earlier746 binary is retained as historical evidence; it predates P0 and is not the deployment handoff. A fresh head762 integration binary preserves the additional view-cache/text-gate changes; its gates and hash are recorded in the JSON evidence. The TCB contents preserve all four writers:752's complete certificate/body updates,749's P0 footer,754's array-boot footer and760's ItemsProf entry. P0 merged the first three in763; P0 and P5 independently restored ItemsProf in767 and766. Their resulting sides are byte-identical and are retained exactly in the fresh768 resolution.

The frozen combined base736 binary is `.worker/c27-boot727/mochid.boot-fixed`, SHA256 `fd7b2ad28df3ef6de34c95293dcbd86f65b0db70050e63887471b327e5bc56c7`. Baseline SHA256 is `a3df0adcdcd2b0ebcbc8a0ee6b43cea7ff04f6fff29693a190f45b7332f5adcf`. Reproduction tools are in `tools/diag/c27-boot727/`; inputs are private stores, never production.

The final fresh-head762 build and all fourteen gate steps pass, including the four integration suites and both default60-edit crash suites. The statement gate preserves7,066 baseline theorems and173 Spec definitions; all eight boot lemmas use only the standard three axioms; text0 and TCB74entries/91files. Runtime fixtures alone use `MOCHI_DISK_FLOOR=1G` and an owned temporary directory because the shared host previously had less than the default10GB floor and `/tmp` returned EDQUOT. No production setting, request cap or crash-edit count is changed. The actual762 Linux binary is `.worker/c27-boot727/mochid.boot-fixed-762`, SHA256 `3c5f37b7d278492f11aed98e56cf1ac05998f2a78822277468cee2d46b7c14cf`. Only this task's board row changes;218 other row blocks remain byte-identical to the refreshed board.

The attempted resolution from762 was refused before WAL because P0 had meanwhile recreated the TCB file in763; its candidate would have placed two inodes at `docs/TCB.md`. The deployed tree guard refused it and nothing was written. A new actual-head workspace768 includes both later identical TCB sides766/767. Their current conflict is `F1513756`; the original `F1142904` was already closed by763. The current resolution names `F1513756` and `L754`, uses the exact common side without altering its contents, and publishes only this report/evidence and this task's board row. All1066Lean sources and all C/header/assembly sources in768 are byte-identical to the fully gated762 sources.

The stronger dirty-base rule for705 is a separate proposal awaiting lead review. This boot change adds no new acceptance gate and rewrites no historical objects or WAL.
