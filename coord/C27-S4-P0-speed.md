# C27-S4-P0 mapped request speed hold

Owner: codex-s4p3. Lead explicitly rejected deploying mapped as the default
because the measured request times were5–11x loaded. Memory alone does not
meet this deployment gate.

## First step: restore loaded default

Bare `mochid serve` selects the loaded parent again. `--footprint` or the exact
environment value `MOCHID_FOOTPRINT=1` selects mapped. `--no-mapped` overrides
either opt-in. Unknown environment values do not opt in.

`mappedServeOptIn_eq` proves the restored boolean policy; `mappedServeOptIn_default`
proves the absent default is false. Both use no axioms. The original mappedServe
function and its four theorem statements/proofs are unchanged. No engine or
Mochi/Spec definition is changed. Kernel build passes with six threads.

The real startup-selection test retains its ten cases and all70 comparisons;
only the expected default and unknown-environment cases change to loaded.
All four integration suites pass with environment unset (loaded default) and
with an explicit --footprint wrapper (mapped opt-in):eight runs, including
crash60 and resource limits. Text checker0, TCB74entries/92files. All Mochi
Lean source bytes match the actual815 baseline; the statement gate is recorded
in .lake/revert/statements.json. Refresh to817 changed only board data.

## Second step: speed gate before another default change

Profile Cove workspace-new and the README landing under mapped mode using
per-request CPU-clock call stacks, alongside the same loaded comparator.
Investigate repeated table/object decoding and full-load compatibility paths.
Make new implementations with equality proofs; preserve existing definitions
and theorem statements, use standard axioms only, and keep the engine gates.

Do not enable mapped by default again until a matched unprofiled comparison
puts every request-table row within about1.2x loaded, with zero mismatches and
the mapped parent still under1GB. Changes816/817 board activity are preserved;
P4's owner definitions will not be rewritten. Existing read/plan functions may
be optimized by additive equal implementations and adapters.

Historical slow numbers are in C27-S4-P0-default.md. They are not deployment
approval. New timings, CPU attribution and proof/gate evidence follow here.
