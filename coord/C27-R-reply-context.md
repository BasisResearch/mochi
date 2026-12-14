# Small-land reply construction and packet context

The reply's owned-file check built historical writer and reachability indexes
even when none of the change's owned inodes had disappeared. On the retained
production-history fixture, the original check takes **831/831 ms** and the
replacement takes **4/5 ms**, with identical complete encoded results. These
are old/new/new/old calls on the same source, with its lifetime held outside
the clocks. The full HTTP comparison and final gates are recorded below.

`Mochi.Impl.Agent.OwnSparse.own` checks distinct written/removed inode candidates
using one grouped directory index. If none is gone, it returns the provably
empty answer immediately. Otherwise `indexed` filters for selected, gone
inodes before preparing the historical indexes. That fallback computes the
same ordered inode/writer lists as the retained original.

The new theorems are `OwnSparse.indexed_eq`, `OwnSparse.own_eq`,
`OwnSparse.ownCheap_eq` and `OwnSparse.ownCheap_eq_sparse`. They quantify over
arbitrary sources, predicates and changes, without validity, clean-tree or
cache-agreement premises. Their only axioms are `propext`, `Classical.choice`
and `Quot.sound`. Existing function bodies, theorem statements and spec
definitions are unchanged. An import in `ReplanReplyFast.lean` installs the
proved compiler rewrite before its caller is compiled. The linked ELF check
confirms that `replyWith` actually calls the replacement; the control ELF
fails that new check.

The differential driver makes **223,477 comparisons, mismatches 0**, including
14,520 nonempty original index results. It covers missing/live/removed and
conflicting inodes, duplicate IDs/paths, cycles, resolve intents, noncanonical
file keys and empty edits. The independent original `indexed` and `own`
functions have no new compiler rewrite, so these comparisons do not merely
compare the replacement with itself.

## Correction to the packet-context ranking

The earlier 1.6–1.8 s attribution to packet context was a harness error: that
interval included releasing the large loaded state at its last use. Holding
the snapshot through a later opaque IO read removes this destruction cost.
The daemon already keeps that snapshot for its subsequent planner call.

The corrected diagnostic uses a noinline nanosecond-clock wrapper, retains
the input and forces the complete result into an IO reference before the
second clock. The linked checker verifies that both clocks surround the
actual native context call. It tests empty and populated memos, including
both tree guards and view entries. These calls take microseconds, not
seconds; the exact measurements are in the evidence JSON. There is no
packet-context production change or claimed speedup. This corrects the
remaining-cost ranking in [the previous report](C27-R-land-small.md).

## Reproduction and provenance

See [the diagnostic instructions](../tools/diag/c27-reply-context/README.md).
The full RPC fixture is the immutable production-history prefix 987 used
in the previous continuation: 2,075 files, 163 historical flag rows, 10,502
tree operations, and the same explicitly generated one-line README land
request. It is not a single-change synthetic repository or a captured live
production request. Its request SHA-256 is
`bc6a08e4a15abad34f0d798a3e73eaf5fc91c1678368cd9089a9ba4e574ca804`.

The control is a frozen local rebuild of shipping source 1021. The candidate
is a local rebuild refreshed through Mochi to 1024; that refresh changed
board metadata, not planner source. Both include the same intervening
upstream improvements. Neither ELF is claimed to be the deployed box binary.
Each replay starts a fresh private loopback daemon in loaded hot mode with
one planner child, uses identical request/seed/flags and forces the complete
HTTP body with a monotonic clock. Boot is excluded. All arms must produce a
fresh clean 988, zero replans and byte-identical entire reply, objects, log
and flags files. No production benchmark write is made.

An exploratory four-run series is retained in the evidence. Its last arm
overlapped our own diagnostic build, so it is not used as the controlled
latency comparison. The clean comparison runs after all builds and gates
have stopped, with both execution orders retained.

## Final validation

The controlled series, in execution order, with all builds stopped:

| Arm | Complete HTTP s | Child planning s | Peak individual RSS KiB |
|---|---:|---:|---:|
| afterA | 9.850851 | 8.683 | 5,284,664 |
| beforeA | 9.852443 | 8.987 | 5,291,968 |
| beforeB | 12.208309 | 11.239 | 5,289,488 |
| afterB | 10.836669 | 9.916 | 5,287,876 |

The first HTTP pair is effectively unchanged; the second improves by 1.37 s.
The spread does not establish a consistent whole-request speedup of a fixed
size. The 831→4 ms isolated check is the specific improvement this patch
demonstrates. Start loads were 6.81, 4.67, 3.81 and 4.81. Keep the complete
table when interpreting shared-machine noise.

All four complete 493-byte replies, objects/log files and flags files are
byte-identical: **mismatches 0**. Every receipt is fresh clean 988, one child,
concurrent=1 and zero replans. The exploratory series also has identical
complete outputs, but is excluded from the controlled latency comparison.
Maximum individual RSS is 5,291,968 KiB (5.05 GiB), including loaded reference
state and fork pages; this is not a sub-1-GB daemon claim.

Corrected cold packet-context times are 37,951/4,188/3,206/3,336 ns; populated
memo times are 5,670/5,060/4,999/4,668 ns. Both return two arrays of 10,502
operations. These are forced native calls with retained inputs, not lazy
zero-millisecond work.

All 17 gates pass: native build 1,141, default build 527, 223,477 differential
comparisons, cold/warm retained context, both linked-call checks, ordinary and
hot remote/retry/crash/limits suites, text **0**, TCB **80 entries/98 files**
and board. The statement audit against pristine 1024 preserves all **8,361**
existing theorem statements and **173** spec definitions, adds exactly the
four equality proofs and reports no meaning-fingerprint or approved changes.
No pinned exception is used. The first ordinary remote run once obtained an
empty fixture conflict ID; preserved pristine and candidate reruns and the
unchanged original/hot suites pass. No test expectation or CLI was changed.

The complete receipts, timings, process samples, comparisons and gate results
are indexed in [the evidence JSON](C27-R-reply-context-evidence.json).

## Final head 1030 confirmation

Refreshed both workspaces through Mochi to head 1030, receiving the upstream
declaration and boot-cache work. The own-file implementation, activating
import and diagnostic driver are unchanged by that refresh. Rebuilt native
1,145/default 527 and repeated all 17 gates successfully. The pristine 1030
comparison again differs only in the two shipping files of this patch.
The final audit preserves **8,377** existing theorem statements and **173**
spec definitions, adds exactly the same four proofs and reports no meaning
or approved changes. Text remains 0 and TCB remains 80 entries/98 files.

A final 1030 replay again lands fresh clean 988 with identical complete
reply, objects/log and flags, zero replans and **mismatches 0**. Its HTTP
time is 13.289358 s and child planning is 12.046 s; this is a combined-head
correctness confirmation, not a controlled latency comparison. Peak
individual RSS is 5,282,676 KiB, below the maximum in the paired series.
The controlled table above retains its original binaries and provenance.
