# Compact declaration statement markers

`DeclMarks` constructs first-occurrence `:=` marker sets as the existing Lean
parser streams each file. It retains declaration metadata and marker IDs,
not line texts. Non-Lean readers stay lazy. The complete ordered reader is
proved equal to `DeclLinesCached.reads` on arbitrary inputs.

Build with `LEAN_NUM_THREADS=6 nice lake build decl_marks_check decl_marks_profile`.
`decl_marks_check` compares the original statement reader on duplicate IDs,
failed and duplicate paths, empty/missing IDs, and arbitrary bytes.
`decl_marks_profile SEED REQUEST` loads a private production prefix, reconstructs
the post-landing snapshot from an explicitly reconstructed request, and forces
old/new/new/old complete declaration reads. The baseline module is compiled
before the new compiler substitution. Parsing and marker construction are
included in the complete-reader timers; isolated statement timers use the
already produced markers and report parser setup separately.

`python3 check_calls.py MOCHID` requires the actual linked current caller to
reach `DeclMarks.reads`. An unchanged baseline must fail this check. Full-RPC
measurements use `../c27-land-gap/replay.py` on a private copy; compare complete
wire replies, object bytes, log bytes, and original edit/read-set verification.
