# C27-R-big-land: tree-name costs

Use a private copy of the Mochi production store. The native check reads it
without changing it and compares the reference loops with the indexed
functions on real trees. It restores all 415 read keys of capfix change 782
from its original base 774, preserving their order.

```
cd tools/diag/c27-big-land
env LEAN_NUM_THREADS=6 nice lake build tree_names_check
/usr/bin/time -v .lake/build/bin/tree_names_check /absolute/path/to/private/head804
```

The final line must be `mismatches 0`. Each timed computation runs in a fresh
native task after the clock starts. Inputs cross an IO reference on each
repeat. Loading the archived state is reported separately from the request
terms. `liveFilesReference` and `readKeysReference` spell out the old loops
so the compilation substitutions cannot turn the oracle into the candidate.

The archived input must include main through 804, capfix 782 and base 774.
Do not use a production directory as scratch. The report in
`coord/C27-R-big-land.md` records store hashes, the full HTTP replay and gates.

The Linux ELF regression check verifies that the linked `Repo.files` actually
calls the proved fast flattener and indexed enumerator, rather than merely
containing their symbols elsewhere:

```
python3 check_calls.py /path/to/mochid
```

To reconstruct the inputs from a captured archive, use fresh output paths:

```
env LEAN_NUM_THREADS=6 nice lake build capfix_fixture
.lake/build/bin/capfix_fixture prefix /path/to/archive /path/to/new-head804
.lake/build/bin/capfix_fixture workspace /path/to/new-head804 /path/to/new-fixture782
python3 replay.py /path/to/mochid /path/to/new-head804 /path/to/new-fixture782 /path/to/mochi /path/to/new-results
```

The HTTP replay creates its own store and client copies, uses loopback and a
single planner, and reports client time plus sampled parent/child RSS and
private memory. It removes remote/token environment overrides. It records
the generated landing receipt and resulting store hashes. A flagged receipt
is expected: the captured base774 is older than main804.
