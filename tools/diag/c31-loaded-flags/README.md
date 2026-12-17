# Loaded flags without a second loaded state

Build here with `LEAN_NUM_THREADS=6 nice lake build loaded_flags_profile`.
The driver reads a private store and writes only its explicit OUTPUT file:

```
.lake/build/bin/loaded_flags_profile old STORE OLD_FLAGS
.lake/build/bin/loaded_flags_profile new STORE NEW_FLAGS
cmp OLD_FLAGS NEW_FLAGS
```

Each process first retains the same `FState.loadB` result, then forces the
complete flag table through an IO reference and writes every row. `old` calls
`loadRowsAncB`; `new` calls `LoadedFlags.fromState`. A missing result fails,
so an unsupported direct path cannot count as a successful comparison.
The original state remains live after the flag calculation. Phase lines
separate loading from flag construction and report RSS and HWM in kB.
This decomposition changes sharing at IO boundaries: the daemon-level cold
boot/first-refresh check is a separate measurement. Compiler substitutions
also depend on imports; inspect the native calls when comparing boot itself.

Run large stores serially under `/tmp/mochi-footcheck.lock`. Use
`/usr/bin/time -v` for process peak, compare the entire output files, and
verify the seed's objects/log SHA256 before and after. Tiny concurrent,
non-clean-row coverage and the actual startup boundary are exercised by
`sh tools/loaded_flags_test.sh` from the workspace root after building
`mochi mochid`. That test forces `--boot-rows-max 0` and removes the flags
cache; it requires the complete reference table before listen and no cold
flags reconstruction inside the first refresh.
