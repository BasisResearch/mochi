# Small-land fixed costs

Run Lake **from `spec/`** so Elan selects its pinned toolchain; `lake -d spec`
from the workspace root selects the root default compiler first.
Build in `spec/` with `LEAN_NUM_THREADS=6 nice lake build mochid mochi smalllandprofile`.
Use an immutable **private production copy at head**, not a production directory.
Run one memory-heavy job at a time under `/tmp/c27s4-footcheck.lock`.

```
smalllandprofile check
smalllandprofile SEED /tmp/small capture
smalllandprofile SEED /tmp/parts parts
smalllandprofile SEED /tmp/whole whole
smalllandprofile SEED /tmp/reads reads
smalllandprofile SEED /tmp/trees trees
smalllandprofile SEED /tmp/reply reply
```

`capture` generates a single appended README line from the exact decoded head,
regenerates the header import graph, and writes REQUEST_PREFIX.request.bin and
REQUEST_PREFIX.flags. It refuses a head that cannot flatten. This is a generated
request, not an original production journal capture. The input store is read only.
The historical flags and loading times are setup, excluded from request timing.

`parts` forces each list or complete encoded action result before reading the
ending monotonic clock. Its IO boundaries can change allocation and sharing;
do not add component times to estimate whole-request latency. `whole` encodes
the complete current guarded planner packet before ending its clock.

For the complete HTTP A/B, use the already-landed `../c27-land-gap/replay.py`:

```
python3 ../c27-land-gap/replay.py BEFORE SEED REQUEST_PREFIX.request.bin OUT_BEFORE --flags REQUEST_PREFIX.flags
python3 ../c27-land-gap/replay.py AFTER SEED REQUEST_PREFIX.request.bin OUT_AFTER --flags REQUEST_PREFIX.flags
```

Use the same request, seed, flags, limits and daemon options in each arm. Reverse
the order for a second pair. Require actual fresh clean landings, compare the
complete `reply-0.bin`, complete `.mochi/objects` and `.mochi/log` bytes, and record
individual parent/child RSS peaks. Boot, planning and HTTP wall time are distinct.
The binaries here are locally rebuilt source revisions, not published box ELFs.

The native `check` keeps the original `builtRootsB` body under a separate symbol
so the compiler equality cannot turn the differential into two calls to the new
function. It includes malformed old lines containing embedded newline bytes.
The byte-array base cache projects exactly to `fileAt` (`cache_lookup`).
`go_eq` proves the streaming comparison equal to the original byte-list
comparison, including embedded newlines. `rootsA_eq` and `roots_eq` preserve
the exact root list; `buildReadsBA_eq` preserves the complete discovered read
list. With no roots, `buildReadsBA` returns before parsing the import graph or building
its nodes/adjacency arrays. The empty import closure is definitionally empty.
The compiler chain `buildReadsB -> buildReadsBM -> buildReadsBA` is
installed in `Hot/LandHB.lean` before the actual landing callers compile.
Check the generated `Mochi/Remote/ReplanPrepared.c` for `buildReadsBA`.

`reads` alternates the original complete build-read function body and the array
version twice each, with a fresh per-call cache in both arms, on one loaded
state. It encodes the complete resulting read list inside each clock and
requires identical bytes. This avoids comparing setup loads across runs.

`trees` alternates the literal original fused `BaseScan.tree` body and the
compiled replacement on the same tree, encoding both complete projections
inside each clock. `BaseScanIndexed.tree_eq` preserves the entire pair for
every operation list; the implementation shares indexed root and location
queries. The compiler equality is imported before `TreeScene.baseCompute`
compiles. `check_calls.py` checks that call in the linked daemon as well as
the byte-array read path. The native check adds 1,111 malformed and ordinary
tree cases to the 166 read cases (1,277 comparisons total).

`reply` splits reply setup for diagnosis. As with `parts`, forcing boundaries
change sharing; these component measurements are not additive and do not
replace the complete HTTP A/B. The `parts` build-read phase calls the linked
`buildReadsBA` implementation explicitly to avoid a different csimp import
order in the standalone driver.
