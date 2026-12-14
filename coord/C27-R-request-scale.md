# C27-R-request-scale: production and Cove request growth

Owner codex-s4p2. First screen at source head1099, board claim1100. Same frozen mochi/mochid binaries, loaded `--no-mapped --hot`, six Lean threads, one planning slot, nice increment10, serial requests, new private loopback stores. No production replay or process changes.

## Finding

**None of the requested kinds grows faster than history in this screen.** Production has1100 landings and Cove16894, ratio15.3581818. Full clone has the largest time ratio,2.798x, only0.182x of history growth; warm workspace-new is next at2.066x, refresh1.798x. These are two different projects, so they screen for a suspect rather than prove an exponent. Production has2261 files versus Cove1271; production starts with186 flagged landings versus Cove0; object bytes grow2.126x, rather than15.358x. Existing flags and checkout shapes are not held constant.

| Request | Production s | Cove s | Time ratio | Ratio/history |
| --- | ---: | ---: | ---: | ---: |
| clone | 10.135 | 28.361 | 2.80x | 0.18x |
| workspace-new-after | 3.371 | 6.964 | 2.07x | 0.13x |
| refresh | 42.677 | 76.734 | 1.80x | 0.12x |
| workspace-new | 5.736 | 10.246 | 1.79x | 0.12x |
| diff | 0.120 | 0.167 | 1.40x | 0.09x |
| status-after | 0.465 | 0.623 | 1.34x | 0.09x |
| conflicts | 18.629 | 19.958 | 1.07x | 0.07x |
| log | 0.065 | 0.064 | 0.98x | 0.06x |
| status | 0.428 | 0.370 | 0.86x | 0.06x |
| land-big | 30.547 | 24.878 | 0.81x | 0.05x |
| land-small | 30.220 | 22.368 | 0.74x | 0.05x |
| show | 0.116 | 0.068 | 0.59x | 0.04x |

Read rows use the median of three retained samples; initial/warm workspace-new, lands, refresh and clone initially have one sample per history. Cold and warm status are kept separate. All50 operations passed their expected exits, including production conflicts exit4 and Cove conflicts exit0. Readable refusals are not counted as fast successes.

## Workloads and validation

Both projects receive identical new text files: small1056bytes/32lines, big251230bytes/2590lines. Neither edits Lean. A stale workspace preserves the same independent local addition while refreshing over both lands. `show` reads the identical small file; `diff` uses numeric `show CHANGE`, the change-diff renderer in this CLI, which has no standalone diff verb. Plain `clone URL DIR` is this client's full-history clone; `--head` is a different checkpoint operation.

Both clones reproduce all final canonical objects/log bytes literally, not only their hashes. Both immutable archives retain their original hashes. The structured evidence retains every timing sample, CPU/queue counters, output sizes, binary/input hashes, workload sizes and peak memory. Process CPU and thread scheduler counters are sampled every250ms; exited child/thread counters can be lower bounds. Shared fork RSS is not summed.

Cold boot is outside all request windows: production123.317s, Cove1119.507s on this copy. Gates owns the separate988 boot replay; this task does not edit or reinterpret that existing bisection. Variable host runnable delay and differing data make these screening ratios approximate; confirm a selected term before attributing a fix.

## Selection recorded with ranking1114

The lead says take the worst non-boot row. Default: take **full-history clone**, the largest ratio even though it does not exceed the history threshold. Its Cove client CPU is21.816s versus8.266s on production; the native pull request itself is7.510s versus2.526s, so profile client validation/decoding first and retain the server term separately. Do not claim a newly found superlinear algorithm from2.80x growth.

@itemsc: this is the unchanged full-history clone/validation path only. Your checkpoint format, partial-store protocol, observational-equivalence work and Main's checkpoint selector remain yours. @gates:988 loaded cold replay remains yours. @P5/P8: profile the full-history validation scan before touching any common mapped scan/cache helper; any selected shared function and default will be recorded here before edits. The initial ranking changed no runtime function; the implementation below is the subsequent client-only cut.

Native1155-job build, helper AST/help, no_sorry_text0, TCB80entries/98files passed; all742Lean sources remain unchanged. The subsequent implementation and its completed gates are recorded below.

[Structured evidence](C27-R-request-scale-evidence.json), [reproduction and counter limits](../tools/diag/c27-request-scale/README.md). Raw replies, stderr, journals and sampled counters remain in `.worker/c27-scale/{prod,cove}-baseline` on aws-dev.

## Implemented clone reduction

The largest ratio was full-history clone. Its native user-CPU profile names SHA-256 schedule/round work first, with substantial fixed-vector/list materialization. New `Mochi.Impl.Fast.Sha256Dense` constructs the16-word input vector through core's array constructor, forms the64-word schedule as the input plus48zero words, inlines the two literal schedule sigma functions, and combines the final eight words directly. The scalar compression loop is retained. Original Hash/Sha256 and Sha256R definitions are unchanged.

Eighteen kernel-checked equalities cover every new computational function, including `Sha256Dense.scheduleInit_eq`, `scheduleStep_eq`, `schedule_eq`, `compress_eq`, `hashFrom_eq`, `sha256_eq`, `put_eq`, `build_eq`, and `PullDense.bootScan_eq`, `checkLoad_eq`, `apply_eq`. `apply_eq_dense` selects the new full-history adapter through the existing compiler substitution chain. Main changes by one import. No shared scan/boot/cache body, checkpoint selector/protocol or existing theorem/spec definition changes. The compiled client calls `PullDense.apply`; the native oracle retains the old validator and hash.

The proofs are unconditional on archive health and hash injectivity and use only `propext`, `Classical.choice` and `Quot.sound`. Original Hash-library proofs and their stricter ceiling remain untouched. Existing compiler/runtime and faithful I/O assumptions remain the same. Hash collisions, duplicate objects, malformed frames, decode failures, missing changes and invalid lands retain their old results/errors, actions and exact WAL batches.

Same-source1114 reversed controls on retained native archive replies (control/new/new/control, one process at a time):

| Archive | Old clone wall mean | New mean | Old CPU mean | New CPU mean | Wall reduction |
| --- | ---: | ---: | ---: | ---: | ---: |
| Production |11.002s|7.914s|9.389s|6.419s|28.1%|
| Cove |23.998s|17.969s|21.526s|15.113s|25.1%|

These are native **client clone replays**: an owned loopback fixture streams the exact canonical object/log response, avoiding another long daemon boot and excluding native server response construction. They do not replace the earlier whole-daemon screen or claim its complete RPC fell by the same percentage. Every one of the eight runs printed the same success and produced literal-byte-identical canonical store files.

Cove client peak RSS is842496–871148KiB (maximum892055552bytes), versus controls695788–697744KiB: an increase, still below decimal1GB. Production peaks441044–451152KiB versus442768–492620KiB. No memory improvement is claimed. The daemon binary is byte-identical before/after at source1114. An explicit64-slot allocation experiment did not improve Cove peak and is excluded; the simpler tested version is retained.

Native/default builds, all eight normal/hot remote/retry/limits/crash suites, and4675 native original-body comparisons pass. Full production and Cove archive validation returns identical actions/canonical batches, `mismatches 0`. The audit checks8498theorems and173spec definitions: old statements, definitions and meanings unchanged, exactly18proofs added, standard axioms only; no_sorry_text0, TCB80entries/98files, board and positive/negative compiled-call checks pass.

[Clone implementation evidence](C27-R-request-scale-clone-evidence.json) retains controlled samples, proof/audit results, native hashes and limitations. After verification, removed only2,297,868,126bytes of owned duplicate clone stores; inputs, raw reports, replies, journals/perf and frozen binaries remain.

## Final integration

Integrated from fresh head1125. Its pristine client is byte-identical to the1114 control; the patched client is byte-identical to the fully gated, measured1114 candidate (SHA256 `3a65f54f3dc0ef97fe8a0cd0a94413b069c2b3e99dbae4ff4e05f12c3234955b`). Its daemon is byte-identical to pristine1125. All751pre-existing Lean files remain unchanged after removing the single Main import; all old protected Mochilib sources/imports and the two new proved modules match the full semantic audit. Seven peer added modules and the peer's Mochid edits are preserved.

Fresh native1175build, source/axiom/text0/TCB/board checks, all eight normal/hot integration suites,4675 native comparisons and compiled-call checks pass again. The complete archive comparisons and controlled timings apply to the exact same client ELF. No shared boot/cache/helper or checkpoint code body was rewritten.
