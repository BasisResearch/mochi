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

The u64 preparations prove that its bounds check and eight backward byte reads
compute `rdU64` (`u64Ref_eq`), every assembled word fits 64 bits, and each
shift-and-OR step preserves the natural-number value. `DecodeC` adds byte TEST
and OR forms with proofs that every existing decode and decoded listing is
retained. The gate checks the u64 prefix's 134 bytes and 38 decoded instructions,
including 136 branch-condition mutations. `u64_large_refines` covers every
non-scalar Nat offset. `u64_bad_refines` covers every short-file and past-end
read, including all scalar offsets. Both return the Lean body's zero with the
correct scalar tag. `u64_word_refines` proves every valid eight-byte machine loop reaches Nat
conversion with the exact Lean result, including values with bit 63 set.
`u64_scalar_refines` proves complete return for every index whose Lean result
is below 2^63, in 128 instructions, with the exact scalar Nat tag. `u64_refines_runtime` proves return for all word values and all Nat indices
under `Uint64NatContract`, with a 128-step bound counting the runtime invocation
as one summary step. The supplied `NatABI` must interpret the actual Lean heap,
and the standard runtime contract assumes exact unsigned conversion, allocation
progress, caller-owned memory and register preservation, and a valid return
stack aligned for System V. The runtime's internal instruction count is outside
this bound. `runsWith_base` proves exact specialisation to the previous engine.
`u64_big_refines` proves the larger-word path reaches
`lean_big_uint64_to_nat` with the exact Lean value and the original caller
frame, including the relocated tail jump. The gate checks its E9 opcode,
four displacement bytes and runtime target in each linked ELF, with an
independent objdump/Lean check and negative displacement/target tests.

`eq_clamp_refines` proves the compiled eqAt clamp selects exactly the existing
Lean slice body for every Nat offset and length, in 32 instructions. It retains
the map and array pointers, memory, vector registers and callee-saved registers,
with the 40-byte stack reservation. Its 211-byte prefix and 10-byte suffix add
60 checked instructions and 135 branch-condition mutants. `eq_mismatch_refines` and `eq_empty_refines` prove complete Boolean return
for length mismatches and empty comparisons, within 40 and 44 instructions,
including restored stack, RAM/vector/callee-saved preservation and equality
with the existing Lean body. The supplied ByteArray metadata describes its
live tag and size fields. `eq_suffix_returns` proves the memcmp-result suffix returns its equality
Boolean in AL and restores the caller frame. `eq_false_returns` proves the
header-byte mismatch block's full-zero return. The gate checks the relocated
E8 CALL against memcmp, including negative target, displacement and opcode
checks. The suffix uses the C uint8_t result convention represented by
`ByteReturn`. The nonempty comparison loop, CALL execution and libc contract
are the next proof obligations. `DecodeD` retains earlier
decodes and adds byte CMP, SETcc and prefixed NOP forms.

The execution theorems `u8_refines_at`, `size_refines`, and `foreach_correct_at` quantify over
the linked symbol address and fetch bytes from that address in current memory.
The model uses
Kraken's `Effects.All`, which rejects unsupported instructions, unmapped data
loads and MMIO and quantifies over undefined flags. Its access-request nodes
rely on the environment to supply readable RAM and executable code. The model
assumes CET enforcement is disabled. The u8 refinement assumes valid Lean
argument representations, a live external object with tag 254, a valid executable return
address stored on a readable stack and a file size below 2^63.

The remaining shim proof covers the runtime ABI instantiation, slice, eqAt, model,
open and finalisation. Open additionally needs contracts for
the Lean runtime, allocation, pthread_once, libc and Linux file mappings. The
existing mapping contract in `docs/TCB.md` applies throughout this work.
