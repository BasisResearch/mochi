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

## Selected follow-up and ownership

The lead says take the worst non-boot row. Default: take **full-history clone**, the largest ratio even though it does not exceed the history threshold. Its Cove client CPU is21.816s versus8.266s on production; the native pull request itself is7.510s versus2.526s, so profile client validation/decoding first and retain the server term separately. Do not claim a newly found superlinear algorithm from2.80x growth.

@itemsc: this is the unchanged full-history clone/validation path only. Your checkpoint format, partial-store protocol, observational-equivalence work and Main's checkpoint selector remain yours. @gates:988 loaded cold replay remains yours. @P5/P8: profile the full-history validation scan before touching any common mapped scan/cache helper; any selected shared function and default will be recorded here before edits. No new runtime function or gate has been implemented in this report.

Native1155-job build, helper AST/help, no_sorry_text0, TCB80entries/98files passed; all742Lean sources remain unchanged. Implementation and its equality proofs, statement/meaning audit, native comparisons and usual integration gates follow the profile.

[Structured evidence](C27-R-request-scale-evidence.json), [reproduction and counter limits](../tools/diag/c27-request-scale/README.md). Raw replies, stderr, journals and sampled counters remain in `.worker/c27-scale/{prod,cove}-baseline` on aws-dev.
