# C27-R-wsnew-cost: bulk replies repeatedly sampled child memory

The expensive workspace-new path sends a 25.27 MB planning packet through the
capped child pipe. The parent called `private_rss` **once per pipe-read loop**,
even when the pipe was continuously readable. A diagnostic replay counted
**436 smaps_rollup probes taking 45.850 s**, versus 8.012 s for the child to
compute and encode the complete plan. This was the largest term.

The patch to `spec/c/mochid_fork.c` leaves 100 ms between completed memory probes,
as the idle poll already did. It bounds poll waits by both the next probe and
the hard deadline, and refreshes the deadline after a potentially slow probe.
It leaves the existing function/ABI, child computation, packet format, private
RSS calculation, memory/time cap values, 8x virtual-address guard, exit statuses,
length validation, reap/kill rules, and FIFO/generation validation in place.
No new function or extern is introduced in the trusted shim.

## Copy and method

Baseline source head1140, claim1141. Fresh read-only production clone: 1,140
landings, 2,337 live files, 138,057,810 object bytes and 62,573 log bytes. The
copy initially had one head. Two small empty sibling changes, numbered 1141 and
1142 on base1140, were generated locally from the existing `doMergeHeads` and
serialized as ordinary submit/land records to exercise the several-heads path.
The fixture loads through the unchanged native loader and daemon runtime checks;
no artificial loaded-state environment is substituted in a measured request.
Its objects/log are 138,057,934 / 62,683 bytes. Only private copies are mutated.

The binaries are current-head native builds, six Lean threads, one planning slot,
loaded `--hot --no-mapped` mode, loopback, nice10 on the shared aws-dev host. Every
full request runs on a fresh private copy and cold daemon; boot is recorded
separately and excluded from request timing. This is a constructed reproduction
of the production branch, not the exact original production HTTP request. The
production journal supplied for C27-R-queue shows `path=bytes` at about 3–6 s
and `path=merge` at 33–45 s; the latter is the expensive branch reproduced here.
Numeric-base workspace-new requests also use the generic child transport.

## Ranking before the change (diagnostic observer enabled)

A native component driver forces the same current planner and its subphases,
retaining its inputs across clocks. The separately assembled component Plan
and HTTP response are **byte-identical** to the whole planner's outputs.

| Scope | Wall s | Interpretation |
|---|---:|---|
| Native RPC, former observer | 65.007 | Cold boot excluded, no contention/replan |
| Diagnostic RPC, former observer | 55.618 | Separate run with only local timing counters |
| Child-transport loop in diagnostic RPC | 49.963 | Contains child execution and probe intervals |
| Memory probes within that loop | **45.850** | 436 calls; largest measured term |
| Child evaluation, including encoding | 8.012 | Overlaps the parent loop/probes |

These intervals overlap; they must not be added into an elapsed-time total.
These preliminary traces also used the older replay harness's own periodic
smaps_rollup sampling. The final comparison below disables those extra map
walks and samples only cheap RSS/HWM counters, leaving the daemon's cap
monitoring as the only memory-map observer.
The ordinary versus diagnostic run difference reflects the shared host, not a
claimed benefit from timing counters. All diagnostic printing/counters are
absent from the candidate binary.

The separate forced component run ranks the actual pure work:

| Phase | Wall s |
|---|---:|
| Complete planner | 5.798 |
| Its checkout action construction | 4.854 |
| Its merge-heads planning | 0.261 |
| Its incremental state extension (`afterOn`) | 0.256 |
| Its changeView / batch extraction / reply split | 0.000 / 0.000 / 0.001 |
| Encode complete analysis packet | 4.344 |
| Decode packet | 0.933 |
| Render HTTP reply | 0.255 |

The pure planner total contains the checkout/merge subphases. This is why cutting
checkout first would miss the largest whole-request cost. A single-head checkout
uses the existing direct byte reply and avoids this generic child-packet path.
The existing loaded-state/sides fixes in C27-P2 are already active; they were not
rewritten. Neither the planning pool nor a serial-lane lock is responsible here.

## Correctness boundary

All **757 pre-existing Lean source files** at head1140 remain byte-identical.
The pure planner and every existing statement/specification are unchanged.
Five new theorems in `Mochi.Remote.ChildChunks` state the decoder obligations:

* `append_toList`: concatenating byte-array chunks gives their ordered byte list.
* `decodePlan_chunks`: read boundaries do not change the original Plan decoder.
* `decodePlan_partition`: chunks partitioning an encoded Plan decode to that Plan.
* `decodePacket_chunks`: the same equality for the existing memo-bearing decoder.
* `decodePacket_partition`: the encoded packet restores exactly the original Plan
  and the existing restored analysis memo.

They use only `propext`, `Classical.choice`, and `Quot.sound` (the first uses just
the first and third). No new axiom, `sorry`, native decision procedure, or
implemented-by/extern override is added. There is no new pure implementation
function whose equality is being assumed.

The C shim remains trusted, as it was before. These are **decoder-boundary
proofs**, not a proof of C, OS clocks, memory observation, or cap scheduling.
They retain the existing assumptions that the fork computes the same pure value
and the pipe carries its bytes unchanged. Accepted-byte/length checks are
untouched. Resource caps remain periodically observed; the change removes the
unintended per-chunk probes, rather than claiming continuous peak observation.
`docs/TCB.md` states the completed-probe cadence explicitly.

## Measurement and gates

The authoritative final pair uses pristine source1148 and the final patch on
source1148, with the same raw fixture/request and a fresh daemon/copy per arm.
The replay harness reads RSS/HWM and scheduler counters, **not smaps_rollup**.
Boot and preparation are excluded from request timing; no other own heavy job
ran during the pair.

| Final1148 pair | Original | Patched |
|---|---:|---:|
| HTTP request wall time | 40.796 s | 17.149 s |
| Planning/child-transport attempt | 37.179 s | 13.401 s |
| Peak parent RSS/HWM (boot plus request) | 6,252,492 KiB | 6,264,604 KiB |
| Peak parent in GiB | 5.963 | 5.974 |

This is **2.38x faster / 57.96% less request time**, with a
11.83 MiB parent-peak increase in this one pair; no memory reduction is
claimed. The reply is exactly 25,271,276 bytes in both arms.
The full reply and resulting objects/log files compare literally equal,
`mismatches 0`. Both return HTTP200 with workspace `ok=true, exit=0`.
The shared land replay's `ok=false` flag only means the reply has no landing id;
the workspace wrapper checks the proper workspace receipt rather than treating
that land-specific flag as success or failure.

Before the final poll-bound edge guard, a separate preliminary1140 ABBA pair
was 65.007/65.366 s original versus21.295/21.954 s patched, also byte-identical.
Those runs used the intrusive old observer and are **not** the final performance
claim. The final guard clamps poll waiting to zero if the next probe becomes due
between clock reads, so it cannot sleep another100ms in that case.

Production's reported38.3s median is close to the final control40.8s. Applying
the observed ratio suggests about16s for comparable production requests; that
is an extrapolation to verify after deployment, not a production measurement.
The existing3–6s single-head byte path is unchanged.

The final control binary SHA256 is
`888285adfbaea82a51380a532f50153d128e0a1e0411370af6c0c78ec9208ef8`; patched is
`0bd1cb9ace7363137e12890ae9c90b407f6acc4365eae6394bcd75048b48f76c`. The box-architecture native candidate is retained at
`.worker/c27-wsnew/bin/mochid.candidate1148` and the integration workspace's
`spec/.lake/build/bin/mochid`. It is x86-64 Linux and has only the existing
system libc/pthread/dl/rt/m dependencies, with no workspace runtime dependency.

Gates pass on both original1140 integration and fresh1148: native/default builds;
normal remote/retry/limits/crash and all four forced-hot suites; all **8,634**
pre-existing theorem statements and **173** Spec definitions unchanged on fresh
head, exact meanings unchanged, no approved changes, just the five new decoder
lemmas; standard axioms; `no_sorry_text: 0`; TCB83entries/101files; board layout.
All pre-existing fresh1148 Lean source is byte-identical. A first statement-check
launch outside the package could not select a toolchain; the correct `spec/`
launch passed, as did the fresh-head repeat. The final trace/observer tools pass
Python syntax/help checks and the actual final pair.

The standalone ABI harness tests empty, one-byte, pipe/growth boundaries, 1 MiB
and 25.27 MB payloads, with exact byte comparison; a shared 512 MiB parent makes
memory probing nontrivial. It also tests time refusal, private-memory refusal and
abnormal-child refusal on both original and final shim sources. Its allocation
case uses volatile page writes, explicitly detects failed allocation, and holds
16 MiB under a 4 MiB private cap, within the existing 8x address-space guard.
All 18 comparisons pass; the final measured private-memory refusals are about
107/109 ms and time refusals about21 ms. No production token or box process is
used by these controls.


## Reproduce on a private copy

The complete hashes, timing rows, receipt/equality checks, gate outcomes and
C ABI controls are in `C27-R-wsnew-cost-evidence.json`. Local raw logs and frozen
binaries are under `.worker/c27-wsnew`; no production mutation is required.

```sh
# Build the component/fixture driver from its own package.
cd tools/diag/c27-wsnew-cost
LEAN_NUM_THREADS=6 nice lake build wsnew_profile
cd ../../..
# SOURCE is an immutable clone; FIXTURE and all outputs must be private/new.
tools/diag/c27-wsnew-cost/.lake/build/bin/wsnew_profile SOURCE FIXTURE capture
python3 tools/diag/c27-wsnew-cost/replay.py OLD_MOCHID FIXTURE FIXTURE.request.bin OLD_OUT
python3 tools/diag/c27-wsnew-cost/replay.py NEW_MOCHID FIXTURE FIXTURE.request.bin NEW_OUT --reference OLD_OUT
```

For statement checking, run `tools/spec_statements.sh` from `spec/` (or set the
explicit toolchain), with absolute old/new package paths. The timing wrapper
selects the RSS-only observer; the old helper's private-memory sampling remains
the default for existing callers that need it. Single-head-only scaling tests
miss this large generic-reply path: include several heads or numeric bases.
