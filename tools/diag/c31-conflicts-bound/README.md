# Local mapped conflicts

`ConflictsBound.nextId_eq` identifies the mapped next-inode counter with the
old whole-store inode bound, using the existing `Rd.Agrees` and `FState.Inv`
premises. `preparedPlan_eq` preserves the complete old conflict plan, including
numeric item order, unknown IDs and both renderers. Its key-cache validity is
discharged by `prepared_keys`, rather than assumed for a saved file.

`ConflictsCold.cold_eq` preserves `ColdRows.cold` on arbitrary readers and key
caches. Prefix checks retain serial line order and certified tree placements
within one immutable request. They keep all old admission failures and the
client's generic fallback. Saved flag rows still use `rowsForMain`'s existing
validation; malformed or absent rows use the cold checker. No disk format or
trusted function is added.

Build in `spec/` with `LEAN_NUM_THREADS=6 nice lake build mochi mochid`. From the
workspace root, compile and run the generated-history differential:

```sh
python3 tools/diag/c31-conflicts-bound/build.py /tmp/conflicts-check tools/diag/c31-conflicts-bound/Check.lean
/tmp/conflicts-check/probe
```

`Loaded.lean` supplies an independent reference: the old loaded rows loader,
`Rd.ofState`, and the unchanged `ConflictsRd.plan`. Build it with the same linker
into another output directory. Run its `probe` from a private store copy; pass
`text` for text output, otherwise JSON. Exit 4 means there are open items.

`bench.py` measures the actual CLI on fresh reflink copies under a 4 GiB
cgroup with swap disabled. Supply `--seed`, `--new`, `--old`, `--flags`,
`--reference` (loaded JSON output), `--text-reference` (loaded text output),
and a new `--out` directory. Use `--cases` to select named matrix rows without
repeating controls. It checks literal replies and unchanged objects/log hashes,
and records wall time, GNU time peak RSS, binary hashes and each private unit's
journal. Its two shared footcheck locks serialize heavy readers. No global
page cache is flushed: cold means no saved flag rows; raw-cold also removes the
copy's footprint directory. The input seed is read only.
