# Newly flagged extension replay

See `coord/C27-R-flagged-extend.md` for the incident and measured results.
All stores here must be private production copies. Nothing in these tools
contacts production. Build with `LEAN_NUM_THREADS=6 nice lake build
flags_extend_profile flags_extend_capture flags_extend_check`.

* `flags_extend_profile STORE` loads the actual ordered flags rows, removes
  the last landing's kept row, times the native `ResolveThin.extendRows` call,
  and compares the entire ordered output with the full cold replay. It records
  process CPU plus **every thread's** run/wait counters. Counter labels retain
  `old_begin`/`old_end` for compatibility; the linked executable, not that label,
  determines which implementation is measured.
* `FlagExtendBaseline` is a noinline measurement boundary, not an independent
  old implementation once ResolveThin is rebuilt. Freeze the **old executable**
  before installing the new import, and compare it with the new executable.
* `FlagMemoBaseline` imports only ResolveReach, before the new compiler equality
  is in scope. Its native entry points provide the independent old memo and
  row-extension oracle for 20,160 varied memo cases and 196 extension cases.
  These include duplicates, cycles, missing objects/dependencies, noncanonical
  paths, non-prefix main, arbitrary kept rows, multi-append and empty input.
* `flags_extend_capture STORE CID OUT` reconstructs a land request from an
  existing change and its actual base files. It requires the ordered reads to
  match the stored object. The intent is deliberately retagged; the replay
  verifier checks identity, agent, dependencies, ordered reads and edit/text
  bytes separately. This is not a claim that it captured the original RPC.
* `check_calls.py DAEMON [CASE_EXE]` disassembles the actual nonlinear caller and
  verifies that it reaches StaleUnseen.memo. The optional case binary must still
  call ResolveReach.staleMemo in its independent baseline. `--old` instead
  verifies a frozen old daemon.

Use `tools/diag/c27-land-whole-rank/replay-timestamps.py` with `--wait-flags`
for the end-to-end private replay. An answered request alone does not establish
that flags extension and generation publication finished: that work is after
the answer and still holds the commit lane. The option waits for both the
saved flags header to match appended log bytes and the publication marker.
Compare complete replies, objects, log and the saved flags table, as well as
normal fixture verification. Run old/new/new/old row measurements sequentially
with identical stores; never run several large copies concurrently.
