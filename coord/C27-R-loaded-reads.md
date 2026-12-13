# Loaded everyday commands

Show, log and diff complete in under one second on the final private Cove
production copy. Status is 1.318 s in the final head-928 repeat, versus 0.715 s
in the preceding head-925 run: its target is not met consistently. Both runs
are retained. These are not deployed-build measurements. Both client and server
need publication.

| Command | Production loaded 882, initial sample | Private control 894 | Intermediate 925 | Final 928 + change | Final client peak |
| --- | ---: | ---: | ---: | ---: | ---: |
| `workspace status baseline --json` | HTTP 400 after 52.343 s | 2.769 s | 0.715 s | **1.318 s** | 75.9 MiB |
| `show spec/Mochi/Impl/Agent/Cli.lean` | 3.260 s | 0.565 s | 0.214 s | **0.265 s** | 16.1 MiB |
| `log -n 20` | 3.043 s | 0.465 s | 0.032 s | **0.033 s** | 11.8 MiB |
| `show 795` (change diff) | 0.997 s | 0.064 s | 0.064 s | **0.115 s** | 15.8 MiB |

Dirty status, including an edit, addition, binary bytes and removal, takes
**1.119 s** in the final run (0.665 s in the preceding run). All five outputs
match the control byte for byte: **mismatches 0**. Both whole store files remain
unchanged. The focused small-store check also compares binary output, JSON,
errors and generation changes, including a new client falling back to the old
server.

`status` here means the workspace status operation from the old 8.8 s row.
Plain `mochi status` reports local disk accounting. There is no standalone diff
CLI in this source; `mochi show CHANGE` is its existing change-diff operation.

## Where the time went

One production read-lane request was profiled per command, using a native client
rebuilt from exact source 882 against deployed loaded build 882. No box job, Git
comparison or full scoreboard was run. File show printed 144,872 bytes after
receiving 511,048 JSON bytes; log printed 3,472 bytes after receiving 378,716;
change diff printed 155,843 after receiving 218,291. HTTP times were 3.202,
2.983 and 0.956 s respectively. Sending and parsing discarded JSON was a large
cost on this connection.

Production status **failed**, rather than taking 52 s to succeed. Only
15,105,806 request bytes arrived before HTTP 400, `short or slow body`, after
51.372 s of HTTP time. It was not retried. The separate body-reader fix from
main is preserved. This task does not claim a successful deployed status run.

The forced private phase profiler localized status's server work to converting
and comparing all file bytes as lists. In one process on the same state, the
complete old encoded status Plan took **863 ms**, versus **324 ms** with native
byte arrays, with identical complete Plan encodings. A separate earlier cold
run was much slower under different host load; it is not used for a speed ratio.
The initial cold whole-file `Flat.of` built 1,916 documents for a single read;
the final read path resolves only the requested file. Log avoids dependency and
written-path analysis and formats only the requested entries. The change-diff
path uses a lightweight path index instead of flattening every file's contents.
Forced complete-output phases took 122 ms versus 390 ms for the old cold diff
reference, and under 1 ms versus 175 ms for log. These phases write their full
output inside the timed action, so they force the work.

Status's client previously also collected the import graph and gate/capture
metadata which status never reads. It now collects only files and base, with a
proof that the old operation observes exactly the same input. Curl's automatic
`Expect: 100-continue` added a further one-second wait because mochid reads the
body without emitting that interim response. The client suppresses this header.
On head 925, a corrected counterfactual removes that suppression and
forces the header: status rises from **0.715 to 1.617 s**, with identical bytes.
The daemon records body reception **10 versus 1,013 ms**, and planning 489
versus 525 ms. On final head 928 the corresponding pair is **1.318 versus
2.221 s**, body reception **26 versus 1,033 ms**, planning 973 versus 1,053 ms. An earlier shim appended both headers and did not actually force
the header; that invalid control is excluded.

The compatibility run found a further loaded-server scheduling cost: tiny
missing-change and empty-log reads occasionally took 29.9 seconds. Each earlier
completed read left an `IO.sleep` deadline occupying a shared worker; after six
such reads, queued continuations waited for an old 30-second timer. Both loaded
read handlers now use the existing nonblocking `Std.Async.sleep` runtime timer,
with the identical UInt32 millisecond budget and the same soft/hard policy.
The mapped handler is unchanged. The regression check adds 15 consecutive small
reads with six workers, independent of the single-sample Cove timings.

## Changes and proofs

All existing `spec/Mochi/` files are untouched by this task. No existing theorem
statement or specification definition changed. The new theorems use only
`propext`, `Classical.choice`, and `Quot.sound`; no new axiom, unchecked tactic
or FFI was added.

| Module | Contract |
| --- | --- |
| `Mochi.Hot.LoadedStatus` | `diff_eq` preserves the old ordered file diff; `run_eq` equals `statusActs`, including all errors and conflicted-base fallback. Native byte equality is exact, not hash-only. |
| `Mochi.Remote.LoadedStatus` | `plan_eq` preserves the entire old Plan for every input; `memo_eq` preserves the previous memo wrapper; `cached_eq` preserves the current head's complete Plan and both replan-cache components, without a new sound-cache premise. |
| `Mochi.Remote.StatusInput` | `status_eq` proves omitted client metadata cannot change status. |
| `Mochi.Forge.CliTyped` | `line_eq`, `logText_eq`, `changeText_eq`, `rawBytes_eq` equal the existing JSON-to-text renderer. |
| `Mochi.Forge.CliLoaded` | `logText_eq`, `change_eq`, `raw_eq` preserve old forge answers while avoiding unrelated work. |
| `Mochi.Remote.CliRead` | `body_eq`, `reply_eq`, `bodyPaths_eq`, `replyPaths_eq` preserve success output bytes and the canonical pinned snapshot's reply. |

The additive GET routes are `/api/cli/log/N`, `/api/cli/raw/PATH` and
`/api/cli/change/N`. JSON requests use their existing routes. The client falls
back to the existing route on any new-route failure, preserving the old errors
and compatibility with an old server. Raw reads keep arbitrary bytes, including
invalid UTF-8. Curl also negotiates the proxy's existing content compression.

The only extra agreement premise is the documented I/O cache responsibility:
the loaded accept loop's private path cache starts empty, is populated from the
exact pinned published snapshot, and is reused only for that snapshot's
monotonic generation. A landing-generation test checks invalidation. The
standard filesystem, TCP, curl and Lean runtime assumptions remain those of
the existing shell; see [TCB](../docs/TCB.md). Existing read admission, watchdogs,
soft deadlines and replan/tree validation remain in effect. Mapped planners and
mapped status are unchanged by this task.

## Reproduction and limits

See the [harness](../tools/diag/c27-loaded-reads/README.md) and
[raw focused evidence](C27-R-loaded-reads-evidence.json). Native build outputs
are rebuilt locally; none are represented as production binaries. The private
data is production-store prefix 897, advanced with normal Mochi pull, with
1,916 files and 21,244,241 content bytes. Exact store hashes, binary hashes,
whole stdout hashes, GNU-time client RSS and curl timings are recorded.

The final replay excludes its boot and workspace creation, uses loopback,
`--no-mapped --hot --plan-pool 1`, and runs show first (cold path cache), log,
diff (same generation's warm path cache), then clean and dirty status. The
894-to-928 native comparison includes concurrent peer changes and varying
shared-host load; it is not an isolated speedup ratio. The same-process pure
comparison and forced Expect control isolate the relevant terms. The log
contents differ from the production sample because the private store prefix
differs; output equality compares old and new binaries on the same private
prefix, not different production generations.

Status still transmits exact workspace bytes, so a slow link can dominate its
wall time. Production's failed initial upload and the loopback success are
reported separately. The loaded parent remains approximately 4.7 GB; no
under-1-GB memory result is claimed here. Production latency after publication
remains to be measured.

## Validation

Native `mochi`, `mochid`, and `loadedreadcost` build: 1,032 jobs, PASS; default
`nice lake build`: PASS, all with at most six Lean workers. Every printed new
proof uses only the standard three axioms.

- `DAEMON=1 tools/remote_test.sh`: PASS, including request-body and invalid-tree responses.
- `tools/remote/retry_test.sh`: PASS.
- `tools/remote/daemon_crash_test.sh`: PASS.
- `tools/remote/limits_test.sh`: PASS, including concurrent admission and hard caps.
- Focused check: 13 cases in each of three client/server arms, mismatches 0.
- Fifteen extra consecutive tiny reads: PASS, maximum new-server read **31.5 ms**
  across both the normal cases and the burst, rather than the observed 29.9 s stalls.
- Whole Cove stdout comparison: mismatches 0; both complete store files unchanged.
- `tools/no_sorry_text.py spec machine tools viewer`: **0 found**.
- `tools/tcb_files_check.py .`: **74 entries, 92 files**, PASS.
- `tools/board.py check coord/tasks`: PASS (existing peer ordinal notes retained).

The workspace was refreshed through Mochi to head 928 before the final build
and gates. The earlier overlapping daemon edit was handled in this same
workspace: keep the own patch, restore the old file through Mochi's versioned
file API, refresh to head, then reapply the patch. No source was byte-copied
between workspaces, no old-base landing or tree-conflict resolution was used.
