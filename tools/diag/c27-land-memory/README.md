# Land planning memory on private copies

Never run a replay against production. Capture and measure immutable private
stores, with only one heavy replay running at a time. The scripts copy only
objects/log into fresh output directories and launch loopback daemons. They
sample only processes launched by that replay.

`land_memory STORE PREFIX capture 0` loads the copy, checks that it has one
head and a flattenable checkout, and writes `PREFIX.request.bin` using the
native request encoder. The command preserves the complete checkout. It does
not write to the input store.

```
cd tools/diag/c27-land-memory
LEAN_NUM_THREADS=6 nice lake build land_memory land_memory_check
.lake/build/bin/land_memory_check
.lake/build/bin/land_memory /absolute/private/store /absolute/output/head capture 0
python3 curve.py /absolute/output/head.request.bin /absolute/output/requests
python3 measure.py /absolute/mochid /absolute/private/store /absolute/output/requests \
  /absolute/output/target --counts 1223 --cap-mib 3222 --require-fit 1223
python3 measure.py /absolute/control/mochid /absolute/private/store /absolute/output/requests \
  /absolute/output/before --cap-mib 8192
python3 measure.py /absolute/candidate/mochid /absolute/private/store /absolute/output/requests \
  /absolute/output/after --cap-mib 8192 --reference /absolute/output/before
```

`RequestCheck.lean` decodes a captured or reconstructed request with the native
array decoder and compares it literally with the native canonical encoder.
`Axioms.lean` prints the dependencies of all twelve engine lemmas.

The import matrix adds 100, 500, 1,223 or 3,000 new files **in addition to** the
unchanged checkout. Each has 100 distinct lines, about 13 KiB per file. The
manifest gives both new and total file counts, content sizes and exact request
hashes. The generator also supplies edits to 100/500/1,223 existing files for
separate controls. These are deterministic representative workloads, rather
than a claim to have recovered itemsc's original failed request.

`measure.py` records the maximum sampled child private resident memory
(Private_Clean plus Private_Dirty, at 250 ms), the child's RSS high-water mark,
and the parent's RSS high-water mark separately. Private samples are lower
bounds on the instantaneous peak. RSS includes shared pages inherited from the
loaded parent and must not be compared with the private cap. A memory refusal
is explicitly recorded, with a check that objects/log stayed unchanged. It is
not a completed uncapped peak measurement. The pool is explicitly one, and
`--land-mem-mb` is explicit; the daemon's `planChildBytes` pool sizing estimate
is not the enforced cap. Timings include host scheduling and sampling overhead.

Every successful reference/candidate pair compares the complete response,
objects and log literally. The native differential driver keeps the original
landing and retry bodies under separate symbols, so compiler equalities cannot
rewrite the oracle. Its matrix includes malformed workspaces, missing bases,
invalid state/cache values, merge/retry failures, and callbacks that append
malformed object or log frames. Both reuse and fallback branches must execute.

`memory-gdb.py` and `memory-symbols.json` are diagnostic probes of existing
x86-64 native symbols. Like other GDB tools in this repository, they require
permission to trace one's own local processes. They read status/smaps only at
phase boundaries; nested phase times overlap, peaks are sampled, and debugger
timings must not be presented as uninstrumented request latency.

The optimization retains the snapshot/merge's existing post-state inside one
planning attempt. Its full actions and memo equal the original planner's, and
its post-state is proved equal to the original reconstruction. Retry recognition
uses that state only when the reply adds no object/log appends; otherwise the
original checked path runs. All retry predicates, tree checks, generation
validation, caps, batches and wire bytes retain their original semantics.

## Loaded total-file follow-up

The new 67-lemma route defers the stored snapshot payload through reporting,
shares compact historical markers, borrows inherited edit/key lists, avoids
empty witness preparation and preserves exact framing and every fallback.
`PayloadAxioms.lean` audits all 67 standard-axiom lemmas; the complete action/memo
checker runs 10,800 cases, framing 4,563 and borrowed markers 25, all mismatches0.

The report in `coord/C27-R-land-memory.md` records total-workspace source-prefix
controls separately from the earlier added-file import curves above. To replay
those canonical raw requests with ordinary loaded HTTP acknowledgements, use:

```sh
python3 tools/diag/c27-land-memory-native/measure.py BIN/mochid PRIVATE_SEED REQUESTS NEW_OUTPUT --corpus cove --loaded --flags PRIVATE_SEED/.mochi-flags
```

Omitted base paths are removed. The 100/500/1,223 controls retain3,222MiB;
3,000 uses an explicit8,192MiB diagnostic cap. Private memory excludes pages
shared with the parent and is sampled every250ms; RSSHWM is separate. A refusal
is never called a completed planner peak or a successful landing.
