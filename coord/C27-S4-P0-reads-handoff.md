# Read handoff to gates after 895/897

The split is agreed on C27-S4-P0 and the work is separate: gates reads,
codex-s4p3 land/refresh, P6 stamped mapped boot. The loaded cold .mochi-flags
path belongs to codex-s4p2 (C27-R-refresh-coldflags).

Use the newer 895 caches and the object-sharing trial rather than the old 824
read timings. Frozen 52e451e7, same pinned f782 client in both modes, Cove main
16894, --hot --plan-pool 1, scratch disk floor 1G. The original four rows are
loaded 5.031/12.678/18.532/12.470 s versus mapped
3.471/5.504/13.312/6.201 s. All now meet 1.2x. Primary parent peak:
4,746,512 -> 954,940 kB. First six commands: 3,827 comparisons, mismatches 0.
The new land-only change has checkedSharedKeys_eq and keeps every certificate.

Two additional checkout cases still block default:

| Case after the README land | Loaded | Mapped | Mapped parent peak |
|---|---:|---:|---:|
| workspace new after --base head |5.002 s|8.119 s|954,940 kB|
| workspace new stale --base 16894 |41.332 s|17.173 s|1,929,152 kB|

The first is 1.62x. The second is faster, but allocates about another 1 GB in
its parent. The server journals 6.594 s and 15.609 s respectively. The ordinary
head checkout uses the byte reply; the old-tip case uses the normal plan route.
handleFoot/planFoot call wsFootAttempt only for wsNew with no explicit base;
wsNewPrefix also matches only that shape. The old-tip case therefore misses
the fast byte path. This is a likely place to avoid materializing ListByte
client writes in the parent; measure rather than assume the allocation source.

The prefix numeric table remains valid across extension (flatPrefix_extend),
but its c is the boot tip, and fileTextsTab uses it only for t.c==requested i.
After the land the new tip misses it. The old requested tip 16894 still matches
this valid table, but currently does not enter the specialized route.
checkoutItemsTab_eq and wsNewBytesTab_eq apply at any i under TabIFor, not just
the current tip; use additive functions/equalities and preserve the existing
canonical declarations. The 895 native/read/HTTP guard and compact-cache
premises should remain intact.

Raw evidence on aws-dev:
ws/s4p0-speed/.lake/shared-next/{cove-loaded,cove-footprint-six}.
Public six-command results: C27-S4-P0-land-results.json. The seventh loaded
refresh was stopped: it was reconstructing a missing flags table in the parent
and reached 14,718,704 kB before any planner child. No warm refresh or complete
seven-command result is claimed. Both six-command stores/replies/workspaces
match. The primary original-four peak above excludes those later diagnostics.

Loaded stays default. With only about 22,000 kB of primary parent headroom to
decimal 1 GB, any retained extra cache needs a fresh whole-head peak check.
