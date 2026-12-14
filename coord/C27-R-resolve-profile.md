# Resolve: validate the requested items

On a private production copy at head965, the same resolve fell from
26.98–33.36 s to 14.92–15.14 s. Planning fell from 25.803–32.499 s to
14.159–14.362 s. Both pairs closed `L964` and `F1562804`, with no open items,
no replans and one planning child. All four complete replies and resulting
object/log stores are byte-identical: **mismatches 0**.

These are locally rebuilt source965 binaries, not copies of the production
ELF. The original source and data were updated through Mochi to head965.
After its peer board conflict was repaired by966, ordinary refresh refused
the dirty conflicted base. The official command
`mochi workspace new resolve-profile --base head --from loaded-reads`
carried exactly six changed/added paths onto head966. No source files or base
markers were copied by hand. This result needs a loaded-server deployment;
it does not claim a post-deployment production measurement.

Final source was refreshed through Mochi to969 and rebuilt. A confirmation
with that binary took 15.091840 s (14.110 s planning), with the same complete
reply, store hashes and exact append bytes. Its planning-child peak was
5,483,884 KiB. Native/default builds and all nine checks passed again there.

## Profile and change

The fixture has 965 landings, 2,018 workspace files and 22,035,129 content
bytes. It resolves the last open landing plus all open file items, using the
displayed head bytes as a private file-conflict decision. Its import graph is
regenerated; facts, policy and pending metadata are absent. This is an explicit
synthetic resolution on a production copy, not the original production RPC.
The request, flags table and complete store are frozen for every RPC arm.

The largest measured preflight operation was the complete conflicts list:
7.628–7.768 s. An `F…` ID makes `idsKnownL` false, so loaded `runResolve`
builds every historical flagged landing's item just to test whether the
requested IDs exist. The full list had already been timed separately while
choosing the fixture IDs; the real planner pays it again.

A later direct forced comparison on the same fixture took 6.177 s for all
162 items and 3.693 s for the two selected items. Their complete selected
JSON values matched the filtered old list exactly.

The remaining forced phases included build-graph reads 2.756 s, shared tree
scenes 2.535 s, snapshot/landing 1.328 s, and the complete reply 7.110 s,
including 4.018 s in its named-item callback. A deeper callback profile put
conflicted-file enumeration at 1.213 s and dropped-file enumeration at
1.375 s; rendering selected IDs took less than one millisecond. An existing
declaration-read shortcut was tested but showed no useful improvement here
and is not part of this change.

`ReplanPrepared.runResolveSelected` validates against the requested items.
It retains the existing early retries, L-only shortcut, refusal order,
workspace preparation and landing path. `ResolveContext` shares the live-file
listing/conflict scan, groups tree operations once for gone-inode tests, and
uses the same context in the reply callback. Its selected list is exactly the
old list filtered by the request's IDs, in the original order.

The compiler equality is registered before `baseResolve` and its callers are
compiled. Merely importing an optimization in the daemon would leave the
previously compiled inner call unchanged.

## Forced end-to-end results

Runs are serial, in before/after and after/before order, with the same
`--no-mapped --hot --plan-pool 1` loopback setup and native child planning.
The clock waits for the complete HTTP response. Boot and cold historical-flags
construction are outside request time. The flags cache is checked against
the exact input log.

| Run | Complete HTTP wall | Journal planning | Receipt |
| --- | ---: | ---: | --- |
| Before1 | 33.361784 s | 32.499 s | clean966, both IDs closed |
| After1 | 14.919000 s | 14.159 s | identical |
| After2 | 15.138481 s | 14.362 s | identical |
| Before2 | 26.979980 s | 25.803 s | identical |

The two-sample medians are 30.170882 →15.028741 s (2.01×, 50.2% less wall
time). The host is shared, so the individual samples and reverse order are
retained. The worst sampled planning-child RSS is 5,517,724 KiB before and
5,510,444 KiB after (5.26 GiB); this includes fork-shared loaded-state pages.
Parent and child RSS are recorded separately and must not be summed as physical
memory. This optimization targets latency, not the loaded-state footprint.

## Proofs and checks

`ResolveContext.dropped_eq` preserves the dropped list for arbitrary tree
operations. `withStore_eq`, `items_eq`, `select_eq`, `extra_eq` and `callback_eq`
preserve complete item and reply values. `find_unknown_filter` and `validate_eq`
preserve the first unknown-ID error, including empty and duplicate requests.
`ReplanPrepared.runResolve_eq_selected` proves equality of the **entire pair
of actions and retained memo**, for arbitrary readers and memos, including
failures and retries. No cache agreement or repository-validity premise is
added. Kernel dependencies are only `propext`, `Classical.choice`, `Quot.sound`.
Existing theorem statements and specification definitions are unchanged.

The independent statement gate compared pristine965 with this change on966:
8,183 existing theorems and 173 spec definitions, no changed statements,
definitions or approvals, `meaning_exact: true`, zero meaning changes and
ten added theorems. The pristine checkout was made through Mochi on a private
store, then removed after the check.

The native retained reference body is itself proved equal to the original
planner. Its 416 complete action/memo packet comparisons pass, covering two
output formats, stale and file conflicts, first unknown IDs in different
positions, duplicates, empty requests, malformed/moved bases, invalid
directories, and retries with empty and retained memos. The existing resolve
oracle and remote/retry/crash/limits suites pass. Native and default builds,
text check, TCB inventory and board checks pass; final head validation is
recorded in the companion evidence JSON.

Raw artifacts: `/tmp/c27-resolve965-*`, `/tmp/c27-resolve*-gates.json`,
`/tmp/c27-resolve-profile-NOTES.md`. Binary, seed, request, response and final
store hashes, process peaks and complete journal lines are retained in
`coord/C27-R-resolve-profile-evidence.json`. Reproduction instructions are in
`tools/diag/c27-resolve/README.md`; the driver never writes its input store.
