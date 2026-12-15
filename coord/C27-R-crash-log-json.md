# Complete durable history in the daemon crash gate

The local log presentation now matches remote: newest first, default20, compact table. The crash gate still grepped unbounded `change N` human lines, so head reported `acknowledged change2 is missing` even when all acknowledged records were durable.

The gate now reads complete `mochi log --json`, selects landed rows, and checks every acknowledged id, exactly N+1 landed entries (the seed plus N edits), no duplicate landed ids, and the existing N distinct acknowledgements. Its cache-versus-replay, quiet restart and kill/retry checks are unchanged. This is a stronger format-independent observation of the same durability requirement.

No daemon/client/Lean/Spec edits in this repair workspace. Native gate receipts are recorded on the board after they complete. The old failing log is retained privately under `ws/s4p0-cove-green/.lake/refresh-roots-head1338-after/default-crash60.initial.log`.

Workflow also counted human lines and matched raw merge metadata. `store_history_check.py` verifies every framing checksum and inspects raw land records and compact merge metadata, preserving count21, unique ids, and merge22 exact ordered deps/agent/intent/empty edits. Human log deliberately hides internal merge rows, so its JSON change list cannot replace that raw assertion. Workflow runs with its existing Mochi-only option.

Validation: all13 daemon runtime suites pass (default five, loaded-hot four, mapped-hot four), including60-edits crash modes with {'default': 8, 'loaded-hot': 5, 'footprint-hot': 1} kills as recorded in raw logs; all six valid/adversarial raw-reader challenges pass; shell syntax, text0, TCB94/114, board pass. Existing Lean sources at fresh1341 are byte-identical to the frozen1338control. Native binaries contain the separately gated, equal refresh wrapper pending performance measurement; this landing changes tests only. Full details and hashes are in the JSON receipt.
