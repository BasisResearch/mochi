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
`ByteReturn`. `eq_header_loop` proves the saved-header comparison loop with its equal-prefix
invariant and exact payload offset, in at most 147 instructions before a
selected continuation. `eq_call_continue` proves the actual relocated CALL
pushes its return address and reaches the linked entry. The pushed slot must
already be RAM. Its return-address and disjoint-memory lemmas check the exact
stack contents and caller-owned frame. `eq_begin_loop` and `eq_payload_prepare` prove the guard/initialisation path
and the payload pointers and length. `eq_memcmp_call` composes CALL, a supplied
standard-libc summary and the return suffix in ten instruction/summary steps.
The libc contract states concrete-range equality, finite return and System V
frame preservation, with explicit runtime availability, stack alignment,
protected-code/return memory and disjoint pushed-slot premises. Its internal
instruction count is outside the bound. `eqAt_bytes_iff` connects byte equality
to the existing Lean body. `eq_header_refines` proves complete Boolean equality with the existing Lean
body for every nonempty clamped slice inside the saved sixteen-byte header,
within 192 instructions, preserving RAM, vectors, callee-saved GPRs and the
return frame. `eq_header_all_refines` includes length mismatches and empty
slices under the same saved-header bound. `eq_payload_refines` proves the payload suffix and its previously matched
prefix return whole-range byte equality within sixteen instruction/summary
steps under the explicit physical-byte, owned-memory and ABI premises.
`eq_refines_runtime` proves the complete entry equals the existing Lean
Boolean for every Nat offset and length and every represented ByteArray, in
200 instruction/summary steps. It covers empty, mismatched-length,
header-only and payload-reaching comparisons. `EqCallMemory` collects the
explicit pushed-slot, ownership, availability and alignment premises. Selected
caller-owned memory and the System V callee-saved GPRs and return frame survive
the call. The loaded bytes, linked memcmp target, address separation, live
object/mapping representations and standard libc contract are supplied. `DecodeD` retains earlier
decodes and adds byte CMP, SETcc and prefixed NOP forms.

The exported slice and model wrappers now reach the linked private `slice`
helper in twenty and ten instructions, with exact argument words and unchanged
RAM, vectors, stack and callee-saved GPRs. `slice_entry_spec` proves the passed
offsets select the original Lean slice under the helper's clamp for every Nat
argument. The gate checks both prefixes, the relocated tail jumps and the
private helper target. `DecodeE` adds the emitted A8 byte TEST while retaining
earlier decodes. The three emitted VEX.128 forms and
the installed Linux client's legacy SSE forms have field decoders and loaded-byte
fetch proofs. Their actual ELF bytes and operands are cross-checked against
objdump and Kraken's assembly parser. The helper's 53-byte scalar prefix and
allocator CALL also pass the linked-byte and instruction checks.
The vector engine preserves the original fetchE instruction effects for other
initial opcodes. CPU/OS AVX enablement and valid full-width RAM accesses are
explicit model assumptions for the VEX sequence. Legacy SSE register writes
preserve the upper destination bits. The full gate passed on the locally
compiled ELF and installed Linux client with 578 named standard-axiom audits,
248 checked instructions and 577 rejected branch-condition mutants per ELF.
`slice_prepare_correct` now proves the mixed fetched engine executes the
seventeen-instruction saved-register/clamp prefix and reaches the allocator
CALL with the original Lean slice bounds for every Nat argument. The proof
preserves selected caller memory and accounts for all save slots and the
56-byte reservation. The generic E8 CALL proof checks return-word and frame
effects in this same engine. Both helper epilogues now return the complete
object pointer and restore the saved caller frame in seven actual instructions
each, given the saved-stack resources. Their two fourteen-byte blocks are
checked in both ELFs. POP effects and the PUSH/POP register round trip cover
every general-purpose register. The complete saved-stack resource is derived
from the four-PUSH snapshot and transported across selected-memory frames.
Both SIMD sequences now construct the exact duplicated size word, with proved
move, unpack and sixteen-byte store effects and selected-memory preservation.
The byte-layout proofs establish exact size/capacity words and the reference
header's tag, reference count and one-byte element width. Each scalar header
instruction now has loaded-byte fetch, mixed-engine dispatch and effect proofs,
with its bytes and instruction AST checked in both ELFs. The complete seven-instruction
VEX and legacy header blocks now establish `ByteArrayMeta`, reference count one,
byte element width and exact capacity. Their continuation theorems preserve all
other GPRs, flags and selected caller memory. The complete 32/31-byte blocks are
also cross-checked against each ELF. The eight-instruction saved-header copy
iteration now transfers the exact source byte, advances the counter and selects
the repeated-loop or short-return edge with selected-memory preservation.
Its twenty-eight-byte block and all operands/branch targets match both ELFs.
`slice_copy_header_correct` proves complete `ByteArrayMemory` for nonempty
slices contained in the saved header, in at most 128 concrete instructions.
The general saved-header loop copies at most sixteen bytes, then reaches the
return or payload-copy block within 131 instruction steps. These results use
the initialized metadata, valid fresh output slots, source reads and the
selected code/metadata/source/caller-memory disjointness resources.
Both scalar setup variants now prove the zero-length return guard and the
nonempty counter/source initialization, including their prefixed alignment
instructions, through the actual mixed engine. The zero-length path takes two
instructions and the nonempty setup takes seven. Their complete 38/39-byte
blocks are checked in the corresponding ELF. The complete helper refinements
below include allocation and memcpy. The seven-instruction payload
block prepares the exact remaining copy arguments and spills the complete
output pointer. Its post-call reload restores every saved pointer bit. Both
blocks and the relocated memcpy CALL match the linked bytes and instruction
ASTs in both ELFs. `slice_memcpy_continue` composes the actual CALL and
reload with a supplied standard-libc effects summary. `memcpy_array_complete`
combines the protected saved-header prefix and copied payload suffix into the
existing `ByteArrayMemory`. The explicit libc contract assumes termination,
valid disjoint source/destination RAM, ABI alignment and preservation of the
selected caller bytes. `slice_alloc_continue` composes the actual allocation
CALL with a supplied successful Lean allocator contract, deriving fresh header
separation and all complete initialization slots. `alloc_call_loaded` allows
the same composition inside a dispatcher with multiple runtime entries. The
allocator implementation, availability, successful allocation and writable
heap RAM remain explicit assumptions. Both complete zero-length post-allocation
paths now return the existing `m.slice i 0` array, restoring the caller stack
and all callee-saved GPRs in sixteen actual instructions. `ArrayReturn` states
the exact existing byte-array representation and selected caller memory.
Both complete private-helper zero-length proofs now cover all saves, clamps,
the actual allocation CALL and supplied runtime summary, initialization and
return in 35 instruction/summary steps. ABI stack alignment and the allocator
CALL slot follow from the concrete save snapshot.
Both exported `mochi_mmap_slice` zero-length refinements now start at the
normal entry, execute argument conversion and the actual linked tail jump,
and return the existing Lean slice with its original caller frame within
55 instruction/summary steps. Loaded-code-scoped slice/model wrapper
continuations and fetchF decoding support composition with multiple runtime
entries while preserving the earlier wrapper theorem signatures.
Both nonempty saved-header paths now compose allocation, the complete header,
setup, byte-copy loop and return. The bound is 23+8 times the byte count, at
most 151 instruction/summary steps after the allocation CALL boundary. They
return the exact array representation, reference count one, byte element width
and exact capacity, with the caller frame and selected memory. The initial
source-read resources and requested clamped array are supplied. `slice_size`
and `slice_byte` relate that array to the unchanged Lean slice body.
The complete private-helper and exported-entry refinements now establish the
original Lean slice for all Nat arguments whose nonempty clamped region lies
inside the saved header. Their bounds are at most 168 and 188
instruction/summary steps respectively, including the allocator summary and
complete return. The source bytes follow from the existing mapped
representation, and the full array header and original caller frame are
proved. New stronger return theorems also expose the exact allocated pointer
and preservation of the allocator-owned size-class header word at offsets
four/five. The earlier return theorem statements remain intact as corollaries.
`AllocAbiContract` supplies a nonnull eight-byte-aligned object, live later
CALL/spill RAM and heap separation from those slots, and implies the original
raw allocator contract. The general prefix-loop theorem now frames all untouched output-tail bytes
and supplies a strict remaining-length fact at its payload handoff.
`slice_memcpy_loaded` composes CALL, libc summary and reload in engines with
multiple runtime entries. The earlier loop and memcpy theorem statements
remain intact as corollaries. `slice_memcpy_returns` completes the actual CALL,
supplied libc summary, pointer reload and epilogue in ten instruction/summary
steps. It establishes the exact completed byte array, full scalar-array header,
aligned nonnull output pointer, allocator-header preservation and original
caller frame. `slice_payload_complete` also includes all seven actual argument
and spill preparation instructions. Its seventeen-step proof starts at the
payload block, derives the suffix byte count and disjoint source/destination
resources, and retains the exact final array and caller frame.
`slice_copy_complete_concrete` covers the complete nonempty copy body in the
actual fetched mixed engine with both allocator and memcpy runtime entries.
It copies every saved-header prefix byte, frames untouched output-tail RAM,
executes the payload block when needed and returns the exact array, complete
metadata and original caller frame. Its uniform bound is 148 instruction/summary
steps, with libc copying represented by the supplied summary. The VEX and legacy nonempty
post-allocation proofs now also cover both complete header initializers and
copy-setup blocks. They return the exact array for every represented clamped
range in at most 162 instruction/summary steps and preserve the allocator's
private header word. The allocation-boundary proofs now
cover every clamped length, including empty results, in at most 164
instruction/summary steps. They execute the actual allocator CALL, successful
allocator summary and complete initialized-array return. `slice_header_source`
and `slice_payload_source` derive both source regions directly from the original
mapped representation and unchanged Lean slice body.

`slice_vex_entry_all` and `slice_legacy_entry_all` refine the original Lean
slice for every natural offset and length from the exported compiled entry.
Both cover empty, saved-header-only and payload-reaching results, with the
exact array bytes, reference count one, byte element width, capacity, aligned
nonnull output pointer and complete original caller frame. Their bounds are
at most 201 instruction/summary steps, including the successful allocator and
standard-libc memcpy summaries. The complete private helper has a bound of
181 steps. The execution uses the actual fetched mixed instruction engine
with two declared runtime entries, checked linked CALL/tail targets and the
existing mapped-source and Nat representations. Successful runtime
availability, valid separated RAM/code/stack and the declared runtime ABI
remain explicit hypotheses.

`model_vex_entry_all` and `model_legacy_entry_all` return the exact existing
mapped-model ByteArray from the exported compiled model entry. They compose
the ten actual wrapper instructions with the complete private slice helper,
including empty files and payload-reaching copies, in at most 191
instruction/summary steps. The full array header, aligned nonnull object
pointer and original caller frame are proved under the same runtime and
memory contracts. `slice_whole` relates the helper result to the unchanged
opaque model, and the scalar-input lemmas connect its raw file-size argument
to the existing Nat-argument representation.

The finalizer's size guard executes in five actual instructions, selecting
the empty free tail or nonempty unmap path with the complete size and map
pointer. Its three preparation instructions reserve the stack, load the
mapped address and spill all map-pointer bits. Its two reload instructions
restore the map pointer and original stack before the free tail. These blocks
run in the fetched mixed engine, with explicit source/spill RAM and selected
caller-memory separation. Their bytes and instruction ASTs, the munmap CALL
and both free tail targets are checked in both ELFs. `munmap_call_loaded` and
`free_tail_loaded` compose the actual CALL/tail instruction and complete
supplied runtime effects in two steps each. Their explicit Linux unmap and
allocator release contracts retain ordinary return-stack RAM, full return
words, System V frames, valid ownership and successful availability/termination
as assumptions. `finalize_refines` proves the complete fetched finalizer in
fourteen instruction/summary steps. Both size branches release the exact map
allocation, every represented payload byte is revoked afterward and the
original caller's selected memory/stack/callee-saved GPRs are preserved. A
larger pre-free frame retains the allocation/heap resources across munmap.
Free availability consumes that proved frame and the revoked-byte facts. The
empty branch supplies its own direct free tail and requires no unmap
availability.

The execution theorems `u8_refines_at`, `size_refines`, and `foreach_correct_at` quantify over
the linked symbol address and fetch bytes from that address in current memory.
The model uses
Kraken's `Effects.All`, which rejects unsupported instructions, unmapped data
loads and MMIO and quantifies over undefined flags. Its access-request nodes
rely on the environment to supply readable RAM and executable code. The model
assumes CET enforcement is disabled. The u8 refinement assumes valid Lean
argument representations, a live external object with tag 254, a valid executable return
address stored on a readable stack and a file size below 2^63.

The remaining shim proof covers runtime ABI instantiation and open. Open additionally needs contracts for
the Lean runtime, allocation, pthread_once, libc and Linux file mappings. The
existing mapping contract in `docs/TCB.md` applies throughout this work.


The initializer gate checks all eight compiled instructions, including both
RIP-relative callback addresses, the relocated registration CALL, the global
class-pointer store and the stack/return suffix. ELF symbols and independent
objdump references establish each linked target. The global slot occupies
eight writable data bytes. The loaded-byte fetch proofs cover every signed 32-bit RIP displacement.
They retain the original decoder and all earlier fixed-byte specializations.
The gate snapshots its linked ELF and prints its SHA-256 before running checks.
Wrong targets, register fields and a changed displacement are rejected.
`init_prepare_callbacks` proves the four fetched entry instructions reserve
the stack and pass the exact foreach/finalizer addresses, preserving RAM,
vectors and the other registers. `lea64_all` factors the existing instruction
effects so signed address arithmetic stays explicit in composition. The
registration runtime implementation remains a supplied contract.

`RegisterClassContract` states the successful standard Lean registry boundary.
It returns a nonnull aligned sixteen-byte class whose two callback words equal
the exact entry arguments. The class bytes are separate from the selected
caller resources. Ordinary RAM, successful finite allocation/registration,
class lifetime, the full return word and System V alignment/frame are supplied
runtime assumptions. `ExternalClassMemory.frame` proves preservation through
byte frames. `register_class_call_loaded` composes the actual CALL and the
complete supplied runtime effects in two instruction/summary steps. These
contracts introduce no axioms. Global publication and the complete initializer
are proved below.

`init_prepare_relocated` proves the four fetched preparation instructions
with arbitrary linked callback displacements. The earlier fixed-byte
preparation statement follows as a corollary. `init_store_loaded` proves the
actual RIP-relative global store writes every class-pointer bit and preserves
selected disjoint RAM. `load_stored_u64` proves exact unsigned reconstruction
for every 64-bit word. `init_return_loaded` proves the real stack restoration
and RET preserve the full class pointer and original caller frame through
every saved return-address bit. The complete initializer proof below composes these blocks.

`init_publish_loaded` composes the actual global store, stack restoration
and RET in three instruction steps. It preserves the registered class bytes,
publishes the exact complete class pointer and restores the selected caller
frame. The class, continuation code and saved return word have explicit
ownership and separation from the global slot. The complete initializer proof below includes entry and registration.

`init_refines_runtime` proves the complete fetched initializer in nine
instruction/summary steps. It reserves the call stack, passes both exact
linked callback pointers, executes the registration CALL and supplied runtime
effects, publishes the complete returned class pointer, restores the stack
and returns through every saved return-address bit. The selected original
caller memory and callee-saved GPRs are preserved. The resulting live class
contains the finalizer and foreach pointers in their pinned ABI fields.
The registered class is disjoint from the selected caller and global-slot
resources. Successful finite registration/allocation, the runtime heap/ABI
interpretation, ordinary separated RAM and the standard runtime implementation
remain explicit assumptions. Constructor/open and actual production mochid
confirmation remain pending.

The constructor's emitted FS-relative canary load and subtraction have exact
loaded-byte and scalar-effect proofs in `Canary.lean`. `decodeG` preserves
every successful earlier scalar decode and translates the two emitted forms
through the pinned semantics at `fsBase + 0x28`. The FS base and live TLS word
are stable thread-local inputs under the explicit OS and hardware assumptions
in TCB.md. An equal saved word makes the actual subtraction set ZF. The gate
checks both complete nine-byte instructions against ELF segments and objdump,
then compares their scalar operands through the independent assembly parser.
Segment, displacement, register and operation mutants must be rejected.

`open_epilogue_loaded` proves the constructor's complete nine-instruction
normal return for both emitted stack-frame sizes. It reloads and checks the
saved TLS canary, follows the actual JNE, restores all four saved registers
and returns the unchanged complete IO result pointer through the full saved
return word. The live caller stack and saved/live canary equality are explicit
resources. The gate checks the entire thirty-seven-byte suffix, every scalar
operand and branch target, both frame encodings and changed branch conditions.
Constructor-body and error-path composition remain pending.

`open_prologue_loaded` proves all eleven entry instructions before the
`pthread_once` call for both emitted local frames. The actual saves establish
the complete caller-return resource. The copied canary, retained path, exact
linked initializer and once-control arguments, selected caller RAM and live
TLS word are preserved through the proved block. All signed 32-bit RIP
displacements are covered. The gate checks its complete fifty-one-byte entry,
every instruction AST, both linked RIP targets and the once-control symbol's
four-byte aligned writable zero-initialized ELF image. Entry and return use
the same checked frame size. Constructor calls and body composition remain
pending.
