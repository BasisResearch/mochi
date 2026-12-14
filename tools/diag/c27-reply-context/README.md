# Fixed reply cost and packet-context timing

Build from `spec/` with `LEAN_NUM_THREADS=6 nice lake build mochi mochid
smalllandprofile leanfacts`. No production benchmark writes. Run memory-heavy
copy jobs serially under `/tmp/c27s4-footcheck.lock`.

```
smalllandprofile check
smalllandprofile PRIVATE_SEED /tmp/reply focus
python3 tools/diag/c27-reply-context/check_calls.py MOCHID SMALLLANDPROFILE
```

`check` compares the retained original index and complete own-file check
against the replacements: 223,477 comparisons, including 14,520 nonempty
index results. Cases include missing/live/removed/conflicting inodes, duplicate
change IDs and paths, cyclic dependencies, resolve intents, noncanonical file
keys and empty edits. Neither old function is rewritten by the new csimp:
it replaces only `ResolveOwn.ownCheap`, while the independent checks call
`ResolveOwn.indexed` and `ResolveOwn.own` directly.

`focus` uses the existing full-history production-copy README fixture. It
pins the input, post-state and snapshot in opaque IO references before the
timed calls and reads them after the clocks. The complete encoded own-file
result is compared in old/new/new/old order on the same retained source.

Packet context needs this lifetime control. The previous `parts` harness
released the loaded state on its last use inside that clock. Its seconds
were not the context function's cost. `contextNs` calls the context between
two nanosecond clocks and stores its complete result in an IO reference
before the second clock. The linked checker verifies the actual clock/call
order. The input snapshot remains held through a later IO read, matching
`Mochid.planAttempt`'s use of `P.S` for the planner after constructing context.
Both empty and populated memos are measured four times; the populated case
includes tree-guard and view entries computed from the same input keys.

For complete before/after HTTP replays, use
`tools/diag/c27-land-gap/replay.py` with identical immutable seed, request and
flags, loaded hot mode, one child, fresh output directories and reversed
pairs. Require fresh clean receipts and compare the entire reply, objects,
log and flags files. Boot and fixture setup are excluded. Record all arms,
host load and individual RSS peaks. These are local source rebuilds, not
published production box binaries.

The pure `OwnSparse` implementation first checks distinct written/removed
inodes with one shared directory index. It builds historical writer and
reachability indexes only when a selected inode is gone. The four equality
theorems cover arbitrary sources and changes, with no validity premise.
