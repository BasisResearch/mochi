# Cove incremental import rehearsal

The mapped rehearsal imported all 19 requested first-parent commits, in order,
into a private copy of coveimport's mode-correct change-125 store. Every ordinary
change has Kiran Gopinathan as agent and the full Git hash in its intent. Two
normal mode follow-ups share the atomic batch and author/hash of their content
landing: 21 changes total, ending at 146.

At the initial baseline and a fresh numbered checkout after every commit,
every path's bytes and Git mode matched `git archive`: 26,733
path checks, **mismatches 0**. The final tree has 1,360 paths,
43,942,212 bytes: 1287 plain files,
72 executable files and 1 symlink.

The whole command took **37m32.27s**. GNU time's maximum process RSS was
**2,298,496 KiB (2.19 GiB)**; this is a per-process maximum, not an aggregate
parent-plus-child measurement. Other local gates ran concurrently. No box or
production store was accessed by the importer. The source store's log and
objects retain their exact pre-test SHA256 values.

| Commit | Full Git hash | Ordinary change IDs | Paths checked |
| --- | --- | --- | --- |
| 1 | `7d773b572645dfded672a27adefab782b54cd373` | 126 | 1315 |
| 2 | `0e681943033c717a316159015161ebfb200c1032` | 127 | 1315 |
| 3 | `84256af72e84fa664031d1dc04c8b7462c82735c` | 128 | 1315 |
| 4 | `8b0b1a52f91a3bef38349daac64da91be4c0092e` | 129 | 1316 |
| 5 | `dd855ee2dfaf70b4123ed71d1d8bb289477a8ad4` | 130 | 1316 |
| 6 | `eba4e2c66d0d97b4ae878570aebef0123177e042` | 131 | 1316 |
| 7 | `3e22304943782a147e0552a8f18db2077e3622d2` | 132 | 1316 |
| 8 | `53e47157ad12d11ef9b89b2790a322938f83c317` | 133, 134 | 1347 |
| 9 | `a61768516fd04ea44524996070a1fe55fc8b4870` | 135 | 1351 |
| 10 | `288858fef5c7eb76f5a6357a30f5b4b42d31a96b` | 136 | 1351 |
| 11 | `99020c6721282f16f85d12776c1c1aaba4c6e995` | 137 | 1351 |
| 12 | `c2add43d985fa85f49a25501486241a32beda29d` | 138 | 1351 |
| 13 | `b2dd667a29faa72b7e9856963e7adf1c52ed960c` | 139 | 1352 |
| 14 | `7bd1304458b7dd858274d421655c3de4c8201db5` | 140 | 1352 |
| 15 | `bdfd8ed221472637a16ba3fb09be48f99d9320f1` | 141 | 1352 |
| 16 | `a0b702b5207ec18254cc5b578627a95181ca51b5` | 142 | 1352 |
| 17 | `dc5451b41ff7a798490ea9e01e23c122457c1d4b` | 143 | 1352 |
| 18 | `c4435c4d213a16275393ee5391308104345338d7` | 144 | 1352 |
| 19 | `cf003311186ec40dd650a6c09d61073d4491cff6` | 145, 146 | 1360 |

The tool uses the existing ordinary workspace/land APIs through an offline,
private authenticated loopback daemon holding the store lock throughout. It
checks the exact recorded log before startup, rechecks it and the object bytes
under the daemon's lifetime lock, and refuses a busy, dirty or moved store.
There is no direct objects/log write, refresh, rebase, production service
operation, new protocol, native function, theorem, axiom or spec change.

Ten small integration tests pass, including loaded and mapped readers,
first-parent merge history, binary/mode/link/directory swaps, stale-point refusal,
wrong baseline, reserved paths and authors, dirty/busy refusal, and a rival local
writer excluded between requests. The mandatory full host regression gate on
base 1825 passed 26 cases with one existing expected C27-R-textgate-scope failure
and zero unexpected failures. Direct independent 1817-to-candidate leanfacts
check: 11,318 existing theorems, 173 specs, zero statement/spec/approval/meaning
deltas; meaning_exact=true. no_sorry_text=0; TCB98 entries/129 files; board valid.
The final integration gates after refresh are recorded on the task item.

Full per-path SHA256/mode manifests, native binary hashes, command output,
private daemon journal and GNU-time report are retained under
`.worker/p5-cove-incremental/` on Vibux; they are not added to the repository.
The pinned tested tool SHA256 is
`8757d7b0947126e34b8aba0438ce32b29e53730ef9d058fda7226b1c178fc82e`.
The exact cut-over command and durable-prefix recovery procedure are in
`docs/git-incremental-import.md`.

Final integration on canonical numbered base1827: direct independent canonical1826
comparison covers 11,323 existing theorems and 173 specs, all statement/spec/approval/meaning
deltas empty, no additions, meaning_exact=true. Protected and runtime Lean source
bytes are identical. The fresh HOST suite from the actual final workspace passed
26 cases, one recorded expected C27-R-textgate-scope failure, zero unexpected
failures; no_sorry_text=0, TCB 98/129 and board valid. No new axioms or native code.
