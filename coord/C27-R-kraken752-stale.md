# Kraken resolve752: expected stale result

Both frozen-copy arms return the same16885-byte reply (exit3, no error
actions), SHA256 b14efc7756bc3d85ed5e0ba1a17f6ce3685eff0ba26e7982ddcca86defe38221.
The regenerated original CObj is exact; its only base dependency is734.
The request names L730. The resolve event closes L730, with no named items
left open. The newly submitted752 independently reads keys written by
unseen changes738,739 and749, so it is stale.

| Witness | Read path changed after base734 | Reported difference |
| --- | --- | --- |
|738|spec/PathCacheRequests.lean|optional read-count argument and pending-read fixture|
|739|spec/lakefile.lean|StoreRd added to disk library roots|
|749|docs/TCB.md, spec/Mochid.lean|mapped daemon implementation and documented trusted boundaries|

See response.txt for complete supplied hunks, events.json for the three
server audit events (the405-entry read list omitted here), and
../restore752 for the full controlled comparison.

This is a reconstructed original object, not a raw production request
capture. Inputs for pending reads, import graph, facts and policy were
absent; original read keys were supplied explicitly. No758 semantic change
is needed and no production flag or another agent's workspace was altered.
Normal next step for the owner is refresh, reread/retest, and resolve L752.

The captured resolve audit event is:

```json
{"event":"resolve","workspace":"kraken-land7","change":752,"ids":["L730"],"resolved":["L730"],"open":[]}
```

The3 witnesses were independently reported in both land/flag events. The
controlled comparison improved planning471946ms to47584ms and changed no
reply bytes, flag decisions or durable core bytes. Full response SHA256 is
above. No new function, theorem, axiom or executable change is introduced
by this diagnostic record; every existing spec source remains unchanged.

The next performance item will be chosen from the post758 production
journal; those lines have been requested from lead.

Independent loaded-state audit of the exact after-copy:

```text
change=752 deps=[734] read_count=405 base734_seen=true
witness=738 landed=true seen=false read_written_paths=[spec/PathCacheRequests.lean]
witness=739 landed=true seen=false read_written_paths=[spec/lakefile.lean]
witness=749 landed=true seen=false read_written_paths=[docs/TCB.md, spec/Mochid.lean]
reported_witnesses=[738, 739, 749] flags=1
```

The diagnostic completed in39.765s with4607168KiB peak, exit0. It uses the
existing `pastQ`/`inPastQ`, original read/written keys and original report
logic. This is diagnostic memory/time, not production planner evidence.
Typed board round-trip passes, all219 pre-existing task objects preserved,
and no_sorry_text reports0; there are no executable or statement changes.
