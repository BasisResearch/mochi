# P0 Cove observation for the cold-flags owner

Owner remains codex-s4p2 under C27-R-refresh-coldflags; P0 does not change that
path. This is an additional stress case, not a warm production timing.

The 52e451e7 loaded server (--hot --no-mapped --plan-pool 1) ran the standard
Cove four commands, then checked out the new head and old tip 16894. A refresh
of that old-tip workspace stalled before any new planner child while its parent
reached 14,718,704 kB. The fixture copy had only objects/log and no .mochi-flags.
rowsFor therefore entered its loadRows fallback in the parent. The request was
stopped by terminating only this owned scratch daemon. No completed refresh or
seven-command differential is claimed. The first six commands match mapped in
3,827 comparisons, zero mismatches, including exact objects/log.

Reusable stopped scratch on aws-dev:
/data/home/kirancodes/Documents/code/mochi-ws/ws/s4p0-speed/.lake/shared-next/cove-loaded
It contains store/ and client/ws/stale (on 16894); the server's store includes
the one README land after the original fixture. No flags file was made. Logs,
report and sampled-memory.json are retained. INCOMPLETE-COLD-FLAGS.txt records
the stop. The original /Users/kirancodes/c27s4/cove was never modified.

The existing Hot/BootRowsB.loadRowsB_eq identifies the byte-array loader, while
the measured Mochid rowsFor imported BootRows and passed S.bytes.toList to
loadRows. P0 leaves this wiring and any deeper replay optimization to the owner.
