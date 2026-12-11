# C27 compiled mmap proofs

Run `machine/kraken/check.sh` from the repository to build the proofs, audit
axioms, compile `spec/c/mochi_mmap.c`, compare the Lean constants with executable
ELF bytes, and cross-check instruction boundaries, ASTs and branch targets with
GNU objdump and Kraken's independent AT&T parser. A linked `mochi` or `mochid`
ELF may be supplied as an argument to check its symbols too. The compiler uses
`-O2 -fPIC -Wall`, matching `mochiMmap` in `spec/lakefile.lean`, with that package's
pinned Lean runtime headers. Set `MOCHI_LEAN_PREFIX` to that runtime's prefix
when elan cannot find it. `KRAKEN_LAKE` and `CC` select the build commands.

This proof package uses buzzsaw's pinned Lean nightly and a source subset of its
Kraken fork, copied with its MIT licence and per-file hashes under
`vendor/kraken`. It imports Mochi's existing mmap definitions directly from
`spec/` and elaborates them under the proof toolchain.

Completed coverage includes the foreach callback's loaded-state witness and
finite total correctness, `mochi_mmap_size`, and `mochi_mmap_u8` for every Nat index,
including equality with the existing Lean accessor. The proofs account for all
nondeterministic flag choices, preserve memory and the System V callee-saved
registers, and check a finite instruction bound. The executable constants cover
the callback and the u8 prefix containing every instruction reachable for valid
Lean objects. The objdump cross-check checks all 27 decoded u8 instructions and
rejects all 60 alternate branch conditions for its four branches. The size
accessor adds 9 checked instructions and 30 rejected branch-condition mutants.
`boxed_size` proves its tagged return word represents the Lean size exactly.

The execution theorems `u8_refines_at`, `size_refines`, and `foreach_correct_at` quantify over
the linked symbol address and fetch bytes from that address in current memory.
The model uses
Kraken's `Effects.All`, which rejects unsupported instructions, unmapped data
loads and MMIO and quantifies over undefined flags. Its access-request nodes
rely on the environment to supply readable RAM and executable code. The model
assumes CET enforcement is disabled. The u8 refinement assumes valid Lean
argument representations, a live external object with tag 254, a readable return
address and a file size below 2^63.

The remaining shim proof covers u64, slice, eqAt, model,
open and finalisation. Open additionally needs contracts for
the Lean runtime, allocation, pthread_once, libc and Linux file mappings. The
existing mapping contract in `docs/TCB.md` applies throughout this work.
