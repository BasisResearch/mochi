# Current warm refresh, including a cached basis

Same frozen 1019 source binary (gated at 1018), `--hot --plan-pool 1`,
loaded explicitly `--no-mapped`, mapped explicitly `--footprint`. Independent
copies of the exact previous warm fixture at 16895 and its actual 47-byte
computed flags table. The initial 16894 workspace is copied read only. A
current-client checkout primes the canonical head basis before the old
f782 client refreshes the stale workspace. This includes the resident basis
in the parent memory measurement. No profiler or own build ran during the
requests; large Cove trials were serialized with the shared lock.

| Metric | Loaded | Mapped |
|---|---:|---:|
| Timed refresh s | 47.556 | 36.260 |
| Parent peak kB | 4,867,468 | 953,024 |
| Child peak kB | 7,160,852 | 2,494,576 |

Ratio 0.76247. The mapped parent is 975,896,576 bytes, below decimal 1 GB.
Startup (701.926/106.939 s) and basis priming (8.769/3.819 s) are separate
from timed refresh. The 31 MB canonical basis stays cached during refresh.

Each arm passes 1,275 workspace/base/read/store checks, mismatches 0, and
both client stdout/stderr comparisons match. The shared input has an
existing local README.md edit: loaded refresh preserved it and matched a
fresh canonical checkout at every other path, base and reads; mapped
refresh matched this fresh loaded result exactly. The obsolete clean-only
reference reported that one expected local edit; its raw diagnostic is
retained. No input or source data was changed to remove the edit. Complete
wire replies are not independently compared in this harness; the planner
and framing equality proofs and the integration suites cover that layer.

This completes P3's land/refresh and retention slice: 1012 carries the live
flat table, 1019 shares canonical basis byte storage, and this matched
current refresh is within the speed and memory bars. Gates owns the
remaining legacy full-status rows, recorded in C27-S4-P0-status-current.
Loaded remains default; P0 integration stays active until the complete
matched request table meets the gate.
