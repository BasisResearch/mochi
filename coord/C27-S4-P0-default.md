# C27-S4-P0: mapped daemon by default

**Deployment hold:** lead rejected the default-on rollout because requests were5–11x slower. The loaded default is being restored; use `--footprint` only for measured opt-in trials. The812/815 instructions below are historical evidence.

Owner: codex-s4p3. Lead authorized the default rollout after evidence802.
Source and evidence landed as change812, flags clean. The source workspace
then reported no edits: all of it is on main.
The change selects the existing mapped engine by default and adds a loaded
escape. No existing engine theorem statement or spec definition changes.

## Deployment

After installing this binary, the existing production command
`mochid serve --port 7878 --token-file /etc/mochid/token --hot` uses mapped reads.
No new flag, environment opt-in or manually built table is needed.
Boot holds the existing store lock, performs WAL recovery, rebuilds auxiliary
`.mochi/footprint/{index,kc,kb,wi,wc,text-index}` tables and maps them before
listening. Required table creation failures stop startup. The ready line
contains `(footprint;`. The optional text index retains its existing checked
fallback to object reads. `--hot` is independent and remains enabled.

| Setting | Parent |
| --- | --- |
| bare `serve`, environment absent | mapped |
| `MOCHID_FOOTPRINT=1` or other nonzero text | mapped |
| `MOCHID_FOOTPRINT=0` | loaded |
| `--footprint`, including environment `0` | mapped |
| `--no-mapped`, including either opt-in and either flag order | loaded |

Rollback by adding `--no-mapped` to the existing serve arguments, or setting
`MOCHID_FOOTPRINT=0` when no explicit `--footprint` is present. Check for an old
environment opt-out if the newly deployed service still starts loaded.
The existing planning-pool sizing policy is unchanged. Measurements below pin
`--plan-pool 1`; preserve that argument if deploying the measured pool shape.
One-shot mode is unchanged. Production deployment and observation are owned by the lead.

Frozen Linux binary:

`/data/home/kirancodes/Documents/code/mochi-ws/ws/s4p0-cap-note/.lake/p0-default805/bin/mochid`

SHA256: `bda8534d1f6b1227f1c8f299fd00e91c542dc4cffc6d59d197f7b792a41cb27f`.

## Gates and proofs

- `nice lake build mochi mochid`, six Lean threads: 921 jobs, pass.
- All four integration suites pass with environment unset (mapped default)
  and with an explicit `--no-mapped` wrapper overriding environment `1`:
  remote differential, retry, crash with60 edits, resource limits (eight runs).
- Ten real startup selections compare replies, writes and store bytes with
  local execution, and check automatic tables:70 comparisons, mismatches0.
- Current two-head dirty-repair HTTP regression:30 commands in loaded,
  mapped-default and one-shot modes, mismatches0. COW sampler regression passes.
- 7611 protected theorem statements and173 spec definitions unchanged;
  `meaning_exact=true`. The only changed Lean source is the shell Mochid.lean:
  a selection helper, four new theorems, its call in main and a doc comment.
- `no_sorry_text:0`; TCB inventory74 entries/92 files.

`mappedServe_default` proves the unset default; `mappedServe_escape` proves
escape precedence; `mappedServe_envOptOut` proves the environment fallback;
`mappedServe_legacyOptIn` preserves every former opt-in without the new escape.
Individual axiom reports use only propext, Classical.choice and Quot.sound
(the default theorem has none). These prove configuration policy, not OS calls.
The engine refinement remains `opsCachedRepairedPrepared_sound`, with the same
successful load, FState.Inv, RdTables.Written and TextIndexWritten premises,
the existing mapped-byte/OS shell boundary, and the v2 invariant scope.
No axiom or foreign primitive was introduced.

## Fresh Cove comparison

Both arms use the same frozen rebuilt daemon, `--hot --plan-pool 1`, fresh copies
of the immutable Cove fixture and the same pinned benchmark client. The new
default arm has no --footprint and MOCHID_FOOTPRINT is absent. The loaded arm
uses --no-mapped. The older pinned client preserves already tracked fixture
bytecode identically in both arms; the current client passes all eight suites.
The existing large-run lock serializes loads. Linux kB here means1024 bytes.
Parent peak is maximum kernel VmHWM across requests and the200ms sampler.

| Measurement | Loaded escape | Mapped default |
| --- | ---: | ---: |
| Boot, seconds | 114.824 | 131.377 |
| Ready RSS, kB | 4361252 | 713008 |
| Parent peak, kB | 4742932 | 733676 |
| Workspace new, seconds | 6.55 | 66.517 |
| Status, seconds | 10.917 | 53.048 |
| README edit landing, seconds | 20.725 | 232.923 |
| Post-land status, seconds | 9.777 | 124.517 |
| Final parent RSS, kB | 4524856 | 494000 |

1281 comparisons, **mismatches0**: all workspace files, request stdout/stderr
and final objects/log bytes match. The mapped parent remains below decimal1GB.
This is not a whole-process-tree bound. P4 compatibility landing children still
load the store, wide reads can exceed1GB in children, and mapped requests remain
slower than the loaded reference. P0 stays active for those separate costs.
The production-prefix773 paired measurements in802 remain historical797
evidence; no production timing is assigned to this rebuilt default binary.

Machine-readable evidence: `coord/C27-S4-P0-default-evidence.json`.
Raw logs/reports, outputs, source gate reports and frozen binaries:
`ws/s4p0-cap-note/.lake/p0-default805/`. Actual refreshes through810 changed only
board data; runtime/test hashes and the baseline runtime from805 were
preserved. The server source and all test inputs are hashed in the evidence.
