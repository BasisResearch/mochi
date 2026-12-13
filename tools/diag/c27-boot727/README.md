# Boot regression diagnostics (C27-R-boot727)

Use private local stores. These tools never need a production replay.

From this directory's `trace` package, build with `env LEAN_NUM_THREADS=6 nice lake build boottrace`. Run `boottrace prefix PRIVATE_COPY NEW_OUTPUT` to save checked raw prefixes at690/704/707/727 and print object payload sizes. It refuses existing output. `boottrace load PREFIX` measures the actual current loader and counts retained tree-past cells. `boottrace small PREFIX` measures only P8's existing `bootScan`; it is not a complete daemon or mapped-table measurement. Source files are read-only.

From the repository root, run:

```
env LEAN_NUM_THREADS=6 nice python3 tools/diag/c27-boot727/boot.py /absolute/path/to/mochid /absolute/path/to/PRIVATE_PREFIX /absolute/path/to/NEW_OUTPUT
```

The Linux-only probe copies objects/log into a new store, starts only its own loopback daemon, sends no requests, records monotonic boot time and parent RSS/HWM, terminates that daemon, and checks both files' SHA256. `--expect-arrays` checks the clean fast path's wiring. Compare frozen before/after binaries in alternating order on the same prefix, with one run at a time.

On a tiny private store, `--dirty-marker --expect-recovery` and `--torn-object-tail --expect-recovery` test the unchanged protocol fallback. Both must restore the clean seed hashes and remove the dirty marker. The torn-tail case intentionally changes its private input copy; the seed stays untouched. The baseline binary has no path marker, so omit `--expect-recovery` when testing it.

See `coord/C27-R-boot727.md` and the JSON evidence for exact inputs, binaries, assumptions, results and the remaining steady-RSS issue.
