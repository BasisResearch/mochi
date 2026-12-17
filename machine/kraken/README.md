# C27 compiled mmap proofs

## Latest local daemon capture

The source-stable head-1009 build produced a 12,019,280-byte local `mochid`
with SHA-256 `fea9cc9332926710c6c41dae0b871e9838cf6081a9df3b4639f361d310ecb91f`.
Its complete mmap gate passed all 450 linked-image reports, objdump checks
and negative checks. The shared shim and reader gates also passed. A
capture of the deployed server executable remains pending.

## Raw reader foundation

The normal `kraken-check` gate also runs `check_mread.sh`. Run that script
directly with an optional reader ELF to check another captured build. Its
default build uses the raw-syscall static flags documented in
`tools/mread/mread.c`. The reader library imports the existing guarded reads
from `Mochi.Disk.RTab2Read`.

`read_word_refines` proves the five-byte compiled inner
word helper returns the existing `rdU64` value in two instructions, given
eight readable bytes, their bounds and a valid return stack. `MappedBuffer`
relates the reader's two-word C structure to stable file bytes and has a
frame theorem. `reader_cell_eq` proves the guarded reader cell agrees with
the existing mapped-table `cellM` under the signed file-size bound.
`cell_part_short_refines` proves the five-instruction short-file branch
returns that guarded cell value for every machine-word index.

`cell_part_refines` covers every short-file, past-end and readable-word path
of `cell.part.0` within 11 actual instructions. Its index-overflow premise is
the check made by the C caller before entering the split helper. The proof
checks the backward jump to the word helper and retains the original caller
frame. `MappedBuffer.load_word` derives the full word from the mapping's
physical byte relation.

`cell_part_refines_exec` also proves every guarded cell path under the
shared reader instruction engine. The compiled 42-byte `need_count` helper
returns within four instructions for short files and thirteen for long,
count-valid mapped tables. `need_count_refines_exec` retains the existing
`R2.Read.rows bytes 1` action and the System V caller frame. Its exact RAM
change is the pushed return word. Selected code, helper, header and caller
return bytes are disjoint from that writable slot. Oversized counts execute
both real CALLs to the linked `damaged` entry within thirteen instructions.
The complete diagnostic path is composed in `need_count_complete_world`.

`reader_rows_reader_refines` proves the 56-byte compiled `rows` helper equals
the existing `R2.Read.rows` action on count-valid mapped tables with a positive
row width. The result includes the action's output, exact quotient and caller
frame. Short files take at most six instructions. Long files take at most
sixteen, including the actual linked header read, capacity guard and DIV.
The exact RAM change is the pushed return word. The code, payload header and
original caller return bytes are protected from that writable slot.
Oversized counts follow both real CALLs to `damaged` within fourteen
instructions. The complete diagnostic path is composed in `rows_complete_world`.

`stepReader` combines scalar, unsigned DIV and VEX decoding from current RAM.
The 64-bit DIV interpretation has checked quotient/remainder bounds and
arbitrary arithmetic flags. Per-instruction executor laws have a proved
instance for this engine. The copy loop executes under these laws, and a
generic instruction-effect refinement transfers the full fill proof to the
same engine. Its new DIV and dispatch interpretations are listed in
`docs/TCB.md` with their hardware-fidelity assumptions.

`reader_memcpy_returns` covers every machine-word length of the static
36-byte `memcpy` in at most `5*n+7` actual instructions. It proves each copied
byte, the returned destination and the System V caller frame. The selected
protected memory contains the code, source bytes and return word and is
disjoint from the destination. The loop proof fetches each load, store,
increment, comparison and branch from the captured code.

`reader_memset_runs` proves the full 207-byte static `memset` for every
machine-word length within `5*n+100` actual instructions. It covers the empty
and short paths, vector setup, optional leading 32-byte store, unrolled
64-byte loop, scalar remainder and common return. Every destination byte
receives the second argument's low byte, the returned pointer is the
destination, and the protected memory and System V caller frame survive.
The selected code and return word are disjoint from the writable destination.

The fill engine extends the scalar decoder with the emitted NOT form and
uses explicit VEX decoding and effects for VMOVD, VPBROADCASTB, VMOVDQU and
VZEROUPPER. The 256-bit store equals the pinned Kraken bit-copy operation.
Proofs check each broadcast byte and the upper-register clearing behavior.
The hardware interpretation assumes CPU and operating-system support for
AVX and AVX2 and stable ordinary RAM. Its three decoder and semantic modules
are listed in `docs/TCB.md` with the instruction-model assumptions.

The guarded word helper also refines `rdU64` in the combined engine. Its
caller-frame proof composes with volatile-register preparation.

`reader_parse_complete` proves the entire 101-byte decimal helper for
every nonempty, NUL-terminated byte sequence. Its guarded natural fold
accepts exactly the ASCII digit updates that fit in 64 bits. Success writes
the exact word and returns one. Invalid characters and overflow return zero
with unchanged RAM. Both outcomes preserve the System V caller frame within
`19*n+10` actual instructions. The proof includes digit conversion, the
high-half reciprocal multiply and shift, every loop iteration and both
return blocks. Output is writable and disjoint from selected code and
caller return bytes. The C callers' empty-input guards and command
integration remain pending.

`reader_line_refines_exec` proves the entire 194-byte `line_of` helper
against the unchanged `R2.Read.lineOf` action for every bounded row with
an ordered interval. It returns both exact output words within 44 actual
instructions. Row zero completes within 21. The proof composes the real
linked word CALLs, both capacity guards, index and byte-offset arithmetic,
zero defaults, output stores, interval comparison and return. It preserves
vectors, protected memory and the System V caller frame. Each optional
word call records its actual pushed return address. The mapped change-table
descriptor is at the emitted RIP-relative location. Stable code, descriptor,
payload and return memory, writable disjoint output and spill words, the
row-index bound and the existing instruction/ABI interpretation are explicit
premises. Malformed-interval handler effects and full command integration
remain pending.

`flush_complete_world` proves the entire 84-byte `flush_out` helper over
an explicit Linux output world. An empty buffer clears its count and returns
within five instructions. Every positive partial write appends its exact
readable bytes and decreases the remaining count. Completion returns with
the count cleared, exact full output, protected RAM, vectors and the System V
caller frame. A zero or negative response follows the real failure instructions
through `exit_group(3)`, retaining an exact output prefix. Every finite CPU/kernel
prefix is safe. A live normal result equals the unchanged `R2.Read.put` action.

`put_char_complete_world` proves the complete 118-byte `put_ch` helper for
every buffer length from zero through 65,536. The nonfull path appends the low
argument byte and updates the full count word in nine instructions. The full
path flushes every positive partial-write prefix before inserting the character
and setting count one. Both paths preserve protected RAM, vectors and the
System V caller frame. Zero and errno replies execute `exit_group(3)` with an
exact emitted prefix. Every finite CPU/kernel prefix is safe. A returning
result represents the unchanged `R2.Read.put` action over observed stdout
followed by the exact pending buffer. Writable disjoint byte/count slots and
the stated Linux/hardware assumptions remain explicit. `SyscallFetch.lean`
proves dispatch from just the two current opcode bytes at either syscall site.

`SyscallArchitecture.lean` fetches the current two-byte SYSCALL opcode and
models admitted long-mode entry, the saved full flags, RCX and R11.
`SyscallReturn.lean` states Linux write and exit-group effects over the current
arguments and readable bytes. It includes arbitrary short and zero writes,
errno values 1 through 4095, and arbitrary returned RCX, R11 and arithmetic
flags. `SyscallMachine.lean` dispatches those actual opcode bytes while
preserving the existing scalar and division effects. The hardware mode,
canonical user PCs and kernel target, RF-clear full flags, CET/FRED-disabled
configuration, stable ordinary user RAM, exclusive captured output streams,
absence of fatal signal delivery, faithful Linux ABI and finite completion of
each kernel operation are explicit environment assumptions. The architectural
entry and native-return adaptation retain buzzsaw's MIT attribution. The Linux
kernel binary itself remains an environment implementation obligation.

The whole-ELF quotation checks symbol placements and instruction bytes,
constructs loaded memories, and proves completion, safety and result witnesses
for these paths. The gate requires 1569 library axiom reports and 207 ELF reports,
all limited to the three standard axioms. It independently checks 1665 quoted
instruction bytes, 54 read-only diagnostic bytes, 446 objdump instruction rows
and 1158 alternate branch conditions. Negative
checks also alter bytes, instructions, copy operands, its branch target, its
whole-ELF return byte and all index-only LEA address fields. Fill negatives
alter vector source and destination registers, store addresses and displacement,
loop increments, NOT operands, upper-register clearing and the branch target.
A second whole-ELF mutation changes the fill code. Rows mutations alter
the divisor, operand width, capacity shift/subtraction, header offset, branch
and linked CALL targets. A third whole-ELF mutation changes its DIV operand.
Count validation adds 42 quoted bytes, twelve instructions, thirty alternate
branch conditions and nine operand/target negatives. Decimal parsing adds
101 bytes, 32 instructions, 76 alternate branch conditions and nineteen
operand/target negatives, including signed extension, reciprocal constant,
MUL operand, digit range, output pointer and every branch target. Line intervals
add 194 bytes, 47 instructions, 168 alternate branch conditions and 34 changed
operands or targets, covering RIP globals, guards, scaled addresses, output
pointers and every linked CALL and jump. A sixth whole-ELF mutation changes
the start-index displacement. The flush adds 84 bytes, 23 instructions,
77 alternate branch conditions and 27 operand, target or syscall negatives.
Its whole-ELF mutation changes the actual write syscall opcode. Separate
whole-ELF mutations change count validation and decimal parsing.
The assembly-parser adaptation checks that omitted-base LEA through a parsed
temporary base, then restores the original absence of a base register.

The pinned proof nightly removed `String.trim`. A compatibility module adds
the exact existing production definition when the declaration is absent and
proves its equality with `trimAscii.copy`. `KeyWrite` imports that module.
Every existing definition and theorem statement is retained.

The checked reader paths assume System V argument and return conventions,
readable selected RAM and stable executable text. The caller overflow checks,
remaining table algorithms, commands, other error-handler and syscall effects, and
inflate remain pending.
The reader stays in the TCB.

Run `bash machine/kraken/check.sh` from the repository to build the proofs, audit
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

The entry proof also has an explicit checkpoint at its actual `pthread_once`
CALL. `open_prologue_continuation` separates that execution boundary from the
original caller return PC. The earlier `open_prologue_loaded` statement is
retained verbatim as a corollary. `open_prologue_boundary` derives every
saved-stack and canary resource at that checkpoint. `open_prologue_world`
and the general `runsWith_optional_world` lifting proof retain external state
through the fetched CPU block in Kraken's `Eventually` semantics.

`LinuxOpenStream` permits arbitrary response streams, including permanent
EINTR. Its `InterruptedPrefix` supplies a finite completion measure when the
OS eventually returns a descriptor or terminal error. The retry composition
uses Kraken's existing decreasing-loop theorem, with each fetched iteration
and terminal continuation as separate obligations. `LibcOpenContract` records
the supplied finite standard-libc behavior, valid path/errno/stack resources,
read-only/CLOEXEC flags, variadic ABI and complete selected caller frame.
The machine result proof uses only the low signed 32-bit libc return value
and allows every upper-RAX bit pattern. `open_result_loaded` proves both
emitted MOV/TEST/JNS blocks, including descriptor/error control flow, exact
zero-extension into RBX, RAM/vector preservation and all undefined AF choices.
The ELF gate checks the six bytes, three boundaries, signed branch operands
and exact descriptor continuation. It rejects changed result registers,
operand width, test operands, conditions and targets. The constructor body,
verified retry iterations and OS/runtime instantiation remain pending.

`open_errno_loaded` proves the actual three-instruction errno load/CMP/JNE
block for every 32-bit number and linked signed displacement. It reads the
live ordinary four-byte errno word, zero-extends it into RDI and preserves
all RAM, vectors and other registers. Exactly errno four reaches the retry
continuation. The incremental near-JNE fetch proof explicitly rejects each
incomplete prefix through the unchanged decoder. The ELF/objdump gate checks
all eleven block bytes, the decoded displacement and terminal-error target,
and rejects changed width/register/errno/condition fields and a changed
linked branch displacement. This extends the checked blocks used by the
pending complete retry iteration.

`open_tag_loaded` proves a live Lean string tag takes the actual retry branch
and leaves the assertion path unreachable. `open_args_loaded` proves all
three argument-preparation instructions for both layouts. It supplies exact
read-only/CLOEXEC flags, the object-plus-32 C-string pointer and zero variadic
vector count, preserving RAM, vectors and other registers. The small layout
uses its earlier saved C-string pointer as an explicit input resource.
`libc_open_call_world` composes the real fetched CALL, its full saved return
address and the supplied finite libc action. Exactly one OS response is
consumed and the resulting errno/int return and caller frame are established.
The ELF gate checks both blocks and the linked open, errno-location and
pthread-once CALL targets. It rejects changed path/flags/vector-count,
string-tag/branch fields and each linked CALL displacement.

The production Lake package exposes `lake script run kraken-check [LINKED_ELF]`.
Its default artifact is that package's built `.lake/build/bin/mochid`. The
script propagates the gate's status and streams its output. The independent
proof toolchain remains pinned in this package. Whole-constructor proof and
direct deployed-daemon confirmation remain pending.

`open_errno_path_loaded` composes the real errno-location CALL, the complete
supplied standard locator and the fetched load/CMP/JNE in five steps. The
full pointer, exact errno, retry/error PC and selected caller resources are
proved together. Ordinary live thread/stack RAM remains a supplied invariant.
`libc_open_call_world_with` retains arbitrary proved complete library effects
through the actual open CALL. The earlier `libc_open_call_world` statement is
retained verbatim and follows from its explicit standard-libc contract.

`open_attempt_result_world` composes the actual open CALL, supplied complete
libc effects and all three fetched result instructions. It consumes exactly
one response and establishes the descriptor or errno-query continuation.
The returned CPU state retains the complete library-result witness and is
exactly the proved RBX/flag update. Ambient live-resource properties can be
carried alongside the functional library result. `effects_all_conj` combines
such complete-effect properties. `effects_all_witness` and `runsWith_witness`
prove that complete effects and total finite blocks have inhabited final
postconditions. Initial whole-image loading remains an open obligation.

`open_errno_retry_loaded` composes the errno-location CALL, supplied locator,
errno decision and valid-string tag branch in seven steps. EINTR reaches the
argument-preparation entry and terminal errno reaches the error continuation.
The selected caller frame and live thread resources survive both paths.
`open_attempt_arguments_world` composes argument preparation, the open CALL,
complete supplied libc effects and result test. It derives the actual libc
flags/vector count, retains the result/ambient-resource witness and consumes
one response. Both layouts reach the same descriptor continuation. The full
loop invariant and constructor continuations remain pending.

`OpenLoopFrame` and its proved composition rules retain selected caller RAM,
the exact stack/path pointers and the unchanged loop registers through real
CALL/return frames and the argument/result instructions. `open_attempt_frame_world`
combines the full attempted open with that frame, ambient live RAM, exact
descriptor bits and the observed errno word. These resource conclusions feed
the pending loop invariant and constructor stages.

`stat_prepare_loaded` proves both emitted two-instruction fstat preparation
blocks. The exact low descriptor bits reach EDI and the stat buffer reaches
RSI at the layout's stack offset. RAM, vectors, flags and all remaining GPRs
are retained. Their bytes and instruction ASTs are checked at the shared
constructor success continuation. The fstat runtime and subsequent constructor
stages remain pending.

`open_interrupted_attempt_world` proves a complete fetched EINTR iteration.
It prepares the arguments, executes the real open CALL and result test,
executes the errno-location CALL and decision, checks the live string tag and
returns to the exact argument entry. The response cursor advances once.
Selected original caller RAM, stack/path pointers, loop registers and live
thread resources survive. Code separation, standard libc contracts, ordinary
errno/stack RAM and the ambient resource invariant remain explicit inputs.
The complete-loop invariant and terminal constructor continuations remain
pending.

`FstatContract` records the supplied Linux native stat ABI, descriptor/file
association, ordinary writable stat/errno/stack RAM and finite library result.
`fstat_call_loaded` proves the fetched CALL and complete supplied effects in
two steps. `stat_result_loaded` proves both emitted TEST/JNE blocks for every
32-bit status, with arbitrary upper RAX bits, unchanged RAM/vectors/GPRs and
all undefined AF choices. The gate checks the linked fstat target, both
status blocks and changed status/condition/target/CALL-displacement fields.
Constructor composition and allocation remain pending.

`fstat_path_loaded` composes the real CALL, supplied runtime and result
TEST/JNE in four steps, retaining the exact size/errno outcome and selected
caller resources. `MallocContract` admits null results and gives the existing
writable-block/freshness frame for nonnull results. `malloc_call_loaded`
proves the actual CALL and finite standard effects. The fetched argument
passes the thirty-two-byte struct size and the three-instruction result
block retains all pointer bits in R13 while selecting null failure.
`map_alloc_init_loaded` proves the following five instructions initialize
NULL/size fields and choose empty-file or mmap control flow. Both initialized
words load back exactly and selected caller RAM is preserved. These proofs
use explicit runtime, writable heap/stat/stack and code-separation resources.
The gate covers their actual bytes, instruction ASTs, linked malloc target
and operand/branch mutations. The complete constructor remains pending.

`mmap_prepared_path_loaded` composes all six fetched libc arguments, the
actual CALL, complete supplied Linux effect and full-width MAP_FAILED
comparison/branch in ten steps. Arguments carry exact length, descriptor,
NULL address, PROT_READ, MAP_SHARED and zero offset. The supplied standard
contract covers both failure/errno and successful file-byte RAM, preserving
selected caller bytes and live thread resources. The complete return word
is retained through the result test. Runtime/OS interpretation, descriptor
association, stable snapshot and ordinary separated RAM remain explicit.
The gate checks both emitted result layouts, all argument fields, the linked
mmap target and corresponding mutations. Header dispatch, short copy, close, wrapping, once
integration and the complete constructor statement remain pending.

`map_header_prepare_loaded` proves the actual four instructions publish the
complete mmap pointer into the struct and select min(file size, sixteen)
for the saved header. It preserves selected caller RAM and the full pointer
loads back exactly. The two emitted qword copy pairs also have loaded-byte
proofs. They copy the exact source lists into the header and preserve flags,
vectors, remaining registers and selected bytes outside the destination.
Generic byte/word lemmas connect scalar reads to complete little-endian
loads and signed-register stores back to every original byte. The gate
checks these real instruction blocks at both layouts' locations and rejects
changed limit, clamp condition, register, index and displacement fields.
`map_header_bulk_loaded` composes the complete 57-byte bulk path in at most
fifteen fetched CPU instructions for header counts eight through sixteen.
Eight bytes take the first close branch. Larger counts take one first-word
iteration and the final close jump. Its exact two-store memory description
and `map_header_qword_memory_bytes` prove every copied byte, including
possibly overlapping first/last words. Selected bytes outside the header
survive. Code and source bytes must be owned separately from the writable
sixteen-byte header. The new count/alignment and branch lemmas preserve
arbitrary signed code relocation and both emitted layouts. The initial
post-once jump and string-tag check also have loaded-instruction proofs.
The gate checks the whole bulk block and initial entry in each ELF and
mutates their control conditions, registers, indices, stride and targets.
The three dispatch compare/test-and-branch blocks now have loaded proofs,
with exact register/RAM preservation and every undefined auxiliary flag.
`map_header_small_loaded` proves the complete four-through-seven-byte path
in six instructions, including both possibly overlapping four-byte stores.
`map_header_tiny_loaded` proves the one-through-three-byte path in at most
eight instructions. The one-byte case requires no halfword source access.
The remaining cases read and store the final two bytes. Both paths retain
selected caller bytes and vectors and reach the common close block. Their
pure memory lemmas prove each saved byte for the corresponding count range.
`WordZeroExtend.lean` adds the emitted MOVZX r32/r64, r/m16 form through the
existing prefix, ModRM and scalar models. Every successful earlier decoder
and disassembly scan result is preserved by proved equality. The gate
independently checks every new instruction boundary, width, operand and
branch target against objdump in both layouts, plus byte-field mutations.
`header_window_load` derives each required first/last word directly from
the represented individual file bytes. `header_dispatch_all_loaded`
composes the complete positive-count selector in at most six instructions.
The three `HeaderCopyWords` loaded theorems retain the descriptor, path,
stack, native map pointer, R14/R15, vectors and selected RAM, while proving
every saved byte. `header_copy_all_loaded` composes this selector and all
copy cases for counts one through sixteen, reaching the same close block
with a uniform twenty-one-instruction bound. It includes overlapping stores
and the one-byte case without an extra source access. Every code block is
checked against each ELF by the existing byte/AST/target gates. `header_publish_copy_loaded` also composes pointer publication and the
min(size, sixteen) clamp with every copy path in twenty-five steps. Its
postcondition retains the complete published pointer, original native size
word, every saved byte and selected caller resources. The proof protects
the new pointer/size prefix separately from the adjacent header, derives
writable header windows from the thirty-two-byte native allocation and
retains the exact represented file bytes across publication.
`header_snapshot_mapMemory` assembles the existing accessor `MapMemory`
representation from this header result and the external object's tag/data
fields. Close, wrapping, once integration, errors, the complete retry loop
and the full constructor statement remain pending.


`close_prepared_call_loaded` proves descriptor preparation, the fetched CALL
and supplied finite Linux libc close effects in three steps. The complete
saved return word is used. `LibcCloseReturn.prepared_frame` retains the
original selected RAM, descriptor register, saved registers, exact stack
pointer and live thread resources. The libc availability/postcondition
supplies standard descriptor effects and executable runtime/kernel behavior.
The gate checks all four constructor close CALL targets and argument blocks
in each ELF and rejects changed argument widths/registers, displacements
and an incorrect close target. Integration with the full constructor remains
pending.


`io_result_words_loaded` proves the actual MOVABS and two stores installing
the sixteen-byte success/error result in three instructions.
`io_result_words_fields` establishes both complete stored words and the
constructor tag byte. The stores retain every selected outside byte.
Ordinary readable allocation words and separation from code and caller
resources are explicit inputs. The gate checks both result blocks in each
ELF and rejects altered reference counts, object counts, tags, payload
registers/offsets and header registers/widths. Runtime allocation and the
interpretation of these fields as Lean IO remain supplied boundaries.
Composition with the constructor and normal return remains pending.


`ConstructorVector.lean` models and proves the fetched constructor VPINSRQ
and memory-to-XMM MOVQ forms. The insertion places the native map pointer
and class pointer in the exact two qword lanes. The load uses the existing
ordinary scalar load effects and legacy vector write. One-step total
correctness includes the fetched bytes and exact next PC. Rejected prefixes
select the existing mixed engine through equality theorems. Both forms
remain part of the supplied hardware interpretation, with AVX or SSE2 support
as applicable. The byte/objdump gate checks the emitted form in each ELF
and rejects six independent changed instruction fields. Constructor wrapping
and allocation composition remain pending.


`external_vex_wrap_loaded` and `external_legacy_wrap_loaded` prove every
instruction of the respective five- and six-instruction external-object
wrapping blocks. The legacy form reads its class pointer from the saved
stack word. Both install the exact reference-count/tag header, class
pointer and native map pointer and retain selected outside RAM.
`external_object_mapMemory` establishes the existing accessor `MapMemory`
predicate from these fields and the retained native mapping and saved bytes.
The byte gate checks each complete block and each instruction's independent
objdump operands, including both lane orders, and rejects ten changed fields
per ELF. Ordinary writable allocation storage, separation, a valid class
pointer and the earlier mapping representation remain supplied. The
allocator/heartbeat/guard sequence, IO wrapping composition, error paths,
retry loop, once integration and whole-constructor statement remain pending.


`class_scalar_load_loaded` proves the small layout's complete relocated
class-pointer load. `class_vector_prefix_loaded` proves both instructions
of the large layout, including its saved stack word. Both support every
64-bit pointer and signed RIP displacement. The additional XMM-to-memory
MOVQ model uses the existing eight-byte store and preserves the previous
engine on rejection. The gate verifies the linked global and all instruction
fields, with wrong-global, displacement and byte mutations rejected.
Readable class-global RAM, writable stack storage and the SSE2 hardware
interpretation remain supplied. Heartbeat and allocator composition remain
pending.


`object_alloc_call_loaded` composes the real object-size move, CALL and
existing aligned allocator contract in three steps. The external and IO
guards consume that contract's nonnull result, deriving their code RAM
from the CALL and allocator frames. The exact normal guard effects retain
all pointer bits and account for undefined AF. `heartbeat_call_loaded`
composes the real CALL with a finite normal runtime return, selected RAM,
callee-saved registers and live resources. Its RAX is unrestricted.
The gate checks both heartbeat and allocation CALL targets and both size
moves and guards in each layout, including every changed byte and branch
condition. These steps still supply the standard runtime contracts.
The complete constructor remains in progress.


`ConstructorStoreBridge.lean` composes both complete external-object
wrapping proofs with the engine that also handles the class stack save.
Its rejection proofs cover every emitted instruction boundary. The earlier
theorem statements are preserved, and the bridge adds no hardware forms.


`io_success_finish_loaded` composes all thirteen instructions from the
success IO-result stores through the real jump, TLS canary check, saved
register restoration and return. It returns the full IO pointer and exact
final RAM. Its future code, canary and stack loads follow from the proved
store frame and supplied owned windows. `ConstructorFrames.lean`
preserves the existing `MapMemory` across retained RAM. The return proof
reuses `OpenSavedStack.lean` to transport the saved caller resources. The gate checks both short jumps and their epilogue targets
and rejects every changed jump byte. Whole-constructor completion
remains pending.


`io_error_finish_loaded` proves the corresponding twelve-instruction
error-result stores and direct normal epilogue. It retains tag one, the
full error payload pointer and the exact final RAM while restoring the
caller. It reuses the existing fetched stores, saved-stack frame and
canary/return proofs and their byte gates.


`external_alloc_ready_loaded` and `io_alloc_ready_loaded` compose the
complete size/CALL/runtime/guard prefixes in six and five steps. They
derive the exact writable object words, fresh-heap separation and retained
caller RAM from the existing allocator ABI and actual CALL store. The
external path also publishes every pointer bit into RBX. ExternalReady
and IOAllocFinish connect these prefixes to the existing wrapping and
normal return suffixes.


`ErrorAlloc.lean` proves the full error-word move into RBX and the error
allocation's own guard displacement. `error_alloc_ready_loaded` composes
its five-step size/CALL/runtime/guard prefix and derives both writable IO
words, fresh-heap separation and retained caller bytes from the existing
allocator contract. The gate checks the third heartbeat/allocation sites,
all block bytes, operands and guard branches in both layouts. The earlier
error decoder and close/free paths remain pending.


`MapMemory.frame_tail` preserves the accessor representation using the
native header copy and mapped bytes from offset sixteen. It permits later
rewrites of the original mapped header. The earlier all-byte frame keeps
its statement and follows as a corollary.


`ExternalReady.lean` composes the complete external allocation and
wrapping paths in eleven VEX or twelve legacy steps. It derives the new
object's complete header/class words, existing accessor `MapMemory` and
retained caller resources from the allocator and stored native snapshot.
Its publication lemma uses separation of the mapped tail from offset
sixteen and the complete native struct.

`IOAllocFinish.lean` connects each complete IO allocation prefix to its
proved stores and full normal return in eighteen success or seventeen
error steps. `IOObjectReturn` records the nonnull full result word, exact
header and payload, tag, restored caller and selected pre-existing RAM.
Allocation supplies both writable words and fresh-heap separation. Future
code, saved caller words and matching TLS canary follow from the CALL,
allocator and store frames. Its mapping frame retains the existing
`MapMemory` using the saved native header and mapped tail.

`DecodeError.lean` proves both actual error-number/path argument moves,
the decoder CALL and full error-word publication into RBX in five steps.
The standard Lean runtime decoder's finite return, availability and
error-value FFI representation remain explicit supplied contracts.
The gate checks both emitted argument blocks, the precise decoder CALL
target and all argument-byte mutants, and rejects a wrong runtime target.
The earlier error-specific close/free paths, heartbeat connections, once,
retry and whole-constructor composition remain pending. The C shim stays
in the TCB until that completion and the FFI connection are established.


`ErrorClose.lean` proves the actual errno capture before close and the
complete descriptor move, capture, CALL and libc return in four steps.
The saved low-int error number survives in R12D through the existing
callee-saved ABI. `ErrorFree.lean` reuses the earlier `FreeContract` to
prove the native pointer move, actual CALL and finite release in three
steps, retaining the selected caller and saved error resources. The gate
checks both emitted captures and the constructor free argument and CALL,
rejecting every changed capture/argument byte and a wrong free target.
Standard close/free availability and external effects remain supplied.
The earlier error locator, decoder continuation and full constructor
still need composition.

`ErrorRoute.lean` proves the three failure entries into the common
decoder CALL, including the full saved path, actual ENOMEM twelve and
the precise short or near jumps. Every emitted route byte and branch
condition is cross-checked.


`OpenLoopBytes.lean` proves the contiguous argument/CALL/result/errno/retry
window has forty-three or forty-four bytes and supplies every fetched
fragment and owned continuation from that single window. Retry frames
retain it across both standard library actions. `OpenRetryContext.lean`
collects the existing hardware, runtime and live-resource premises and
composes the fetched complete iterations. `complete` proves any finite
EINTR prefix reaches its first terminal open result, retaining the exact
response index, descriptor/error bits, errno and original caller frame.
`permanent_interruption` proves every finite prefix of an everywhere-EINTR
stream returns to the next loaded argument boundary with the same frame.
The context requires finite standard libc/locator effects, availability
along the selected stream, a valid borrowed string, readable owned code,
ordinary separate call slots and the original selected caller resources.
The gate checks the whole contiguous window, both linked CALL targets,
every instruction boundary/operand and branch target, and rejects every
changed byte and alternate condition. Whole-entry constructor composition
and the opaque open/model FFI interpretation remain pending. The shim
stays in the TCB.


`OpenTerminal.lean` connects the finite retry proof to both concrete next
stages. A descriptor reaches the exact fstat-preparation entry. A terminal
error executes the actual errno locator CALL and decision, reaching the
error-path argument block with its exact positive errno. The original
selected caller frame and precise response index survive both outcomes.
`ErrorDecodeCall.lean` proves the shared decoder CALL/publication in three
steps and the complete open, mmap and ENOMEM routes in five/six/six steps.
Their final full error word has the supplied decoder's exact representation
for the original path and number. `ErrorLocateClose.lean` connects the
locator, descriptor move, capture and close in six steps, retaining the
zero-extended saved errno even when close changes its own errno result.
`HeartbeatIOFinish.lean` connects each actual heartbeat CALL with allocation
through complete error/success normal returns in nineteen/twenty steps.
The success theorem retains the saved-header mapping. Every future code,
TLS and saved-stack load follows from the heartbeat/allocator/store frames.
These reuse the existing standard library/runtime contracts, availability,
ordinary separated call slots and logical error representation. The gate
uses the already-checked emitted windows and adds each new theorem to its
standard-axiom audit. Whole-entry constructor composition, dynamic selected
heap resources and the opaque open/model FFI interpretation remain pending.
The shim stays in the TCB.


`ExternalMapResources` retains the existing complete allocation/wrapping
result together with its readable next CALL word and fresh object/stack
separation. Both stronger wrapping proofs derive these from the existing
`AllocAbiReturn` and preserve them through every actual object store.
The earlier wrapping theorem statements remain verbatim and use the
stronger results through projections. `call_separate` permits the selected
memory set to grow by the new object's complete twenty-four bytes.
`ExternalIOFinish.lean` uses that enlarged selection for the next actual
heartbeat and IO allocator. It derives the first pushed-word availability
and separation from the wrapped result. The complete twenty-step success
suffix returns `MappedIOObjectReturn`, including the exact IO object,
nonnull external payload, complete external header/class words, saved file
bytes and original constructor caller frame. Standard runtime contracts
and finite allocation availability are instantiated for the grown set.
No instruction or runtime contract changes. Whole-entry completion, the
remaining constructor resource composition and opaque open/model FFI
interpretation remain pending. The C shim stays in the TCB.


`ElfInput.lean`, `ElfSymbol.lean` and `ElfText.lean` adapt buzzsaw's MIT-licensed
whole-file byte input and ELF placement method. The input elaborator quotes
every raw file byte in balanced storage. Each compact leaf holds a
little-endian numeral. Its checked equality to the original byte-array
leaf covers every byte and the outside-leaf fallback. Closed kernel certificates check
its complete storage shape and length, all eleven C function placements,
section and string-table bounds, and correspondence with the executable
file-backed PT_LOAD. Python proposes search indexes. Lean checks every
placement against the same complete input. Attribution and source hashes
are in LICENSE-buzzsaw and buzzsaw-provenance.json.

`symbol_loads` constructs a finite current-text memory witness.
`symbol_prefix_loaded` supplies a checked instruction prefix from any current
text image with the certified placement. `u8_refines_elf` and `size_refines_elf`
connect that image to the existing total u8 and size refinements at their
actual relocated symbol addresses. Its map/model representation, Nat ABI, valid
caller return and current text relation remain explicit. Native loader
permissions, relocation and runtime symbol binding remain part of the
hardware/loader interpretation. Whole-entry constructor loading, completion
and opaque open/model FFI interpretation remain pending.

The gate creates a fresh whole-ELF Lean certificate after compiling the
exact-flags shared shim and for the captured linked ELF. Each certificate
checks forty-five named standard-axiom reports, including complete literal
storage, all function placements, exact u8/size bytes, their relocated
refinements, finite code-loading witnesses, safety for every execution prefix
and final-state completion witnesses. It also checks rejection of incorrect
symbol indexes, load indexes and file offsets.
The existing objdump, target and mutation checks also run on those images.
The C shim stays in the TCB.


`Safety.lean` derives admitted effects for every prefix from each existing
finite total-correctness proof. It also derives an inhabited final state at
the caller return through the existing effects witness. The artifact's u8
and size statements provide code-loading witnesses and pair these safety
and completion consequences with the exact Lean accessor result. Their
bounds are twenty-eight and sixteen decoded instructions. Complete constructor
loading and the opaque open/model FFI connection remain pending.


`ElfFstat.lean` derives the descriptor/stat-buffer preparation, native fstat
CALL and result test from the same loaded whole ELF and fixed fetched CPU.
Its native resources retain the writable stat buffer, signed descriptor,
errno address, aligned call stack, selected memory frame and finite native
fstat contract. The generated image certificates check the preparation and
CALL/result bytes, linked target and C-span separation. Both native outcomes
reach their exact size/error branch with every-prefix safety and an inhabited
final-state witness. Later error/return resource factories and the
opaque FFI interpretation remain pending. The shim stays in the TCB.

`ElfMalloc.lean` derives the thirty-two-byte allocation argument, actual CALL,
full pointer save, null test and both successor branches. Its physical inputs
retain the native allocation contract, availability, call-slot memory, stack
alignment and protected result instructions. `ElfMapInit.lean` derives all five
instructions that load st_size, initialize the two map words and select the
empty/nonempty path. Its physical resources retain readable stat storage,
writable map words and the selected code/memory separation. Both checked ELF
images carry completion, every-prefix safety and final-state witnesses for
these blocks. Their original specifications and theorem statements are
preserved. Full constructor composition, later error/return factories and the
opaque FFI interpretation remain pending. The shim stays in the TCB.

`IOEngine.lean` and `IOResources.lean` derive every compiled instruction in the
successful IO-return suffix from the complete ELF. The native allocation and
heartbeat contracts, wrapped-object representation, saved caller stack, TLS
canary, live memory, code ownership and finite availability form the physical
premises. The builder derives the argument, CALL, guard, full result-header and
payload stores, jump, canary check and caller return. It also derives all C-step
equations, linked native targets and C/native separation. Each image has a
checked twenty-step completion to the represented IO object and original caller,
every-prefix safety and an inhabited final-state witness. Whole-constructor
resource composition, later error factories and the opaque FFI interpretation
remain pending. The shim stays in the TCB.

`ExternalEngine.lean` and `ExternalResources.lean` derive the emitted VEX
external-object allocation and wrapping prefix and compose it with the fetched
IO-return factory. The physical continuation supplies native IO resources for
each represented wrapped object. Full-text preservation follows from its
selected caller-memory frame and text ownership. Every C argument, CALL,
guard, header/class/map store, packed vector operation and later IO instruction
comes from the checked ELF. Native bindings and availability, class/mapping
representation, selected ownership, saved stack and TLS remain explicit.
The current Linux images require 161 artifact reports, including thirty-one-step
completion from external allocation through the represented caller return,
every-prefix safety and a final-state witness. The 149-report legacy-layout
checks remain available while its external wrapping factory is pending.
Whole-constructor resource composition, later error factories and the opaque
FFI interpretation remain pending. The shim stays in the TCB.

`HeartbeatVexResources.lean`, `ClassVexResources.lean` and
`CloseVexResources.lean` realize the remaining successful close/class/heartbeat
prefix in the same fetched CPU. The scalar class load is checked against the
initializer's registered class slot. Native close preserves that word and the
full loaded text through selected ownership. Physical heartbeat and allocation
continuations feed the fetched external-object and IO-return builders. The
current Linux images require 181 artifact reports, including thirty-seven-step
completion from descriptor preparation through the represented IO object and
original caller return, every-prefix safety and a final-state witness. Native
ABI/bindings, live mapping/class memory, caller stack/TLS and ownership remain
explicit. Whole-constructor resource composition, error factories and the opaque
FFI interpretation remain pending. The shim stays in the TCB.

`ErrorIOResources.lean` fetches the error heartbeat, allocation, result header,
canary and caller return. `ErrorFootprintResources.lean` selects one actual live
error footprint and retains its representation across those stores. It proves
the existing `ErrorWithFootprint` interpretation for that witness. The older
universal-footprint continuation includes footprints that leave no room for a
fresh nonempty allocation. The fetched physical wrapper carries a selected
footprint with sufficient allocator resources and proves the original result
predicate. Existing definitions and theorem statements are preserved.

`DecodeErrorResources.lean` composes the actual decoder CALL, native return,
error-pointer publication and error IO suffix in twenty-two modeled steps.
`ErrorRouteResources.lean` fetches the open-error, mmap-error and ENOMEM argument
moves and backward jumps. Current Linux images require 229 artifact reports,
including twenty-four-step open-error and twenty-five-step mmap/ENOMEM returns,
every-prefix safety and final-state witnesses. These instances use the selected
physical footprint and derive every C instruction equation from the complete
ELF. Native decoder/allocation/heartbeat ABI and bindings, selected memory and
stack/TLS, finite availability and represented-error frame stability are explicit.
Whole-constructor resource composition and the opaque FFI interpretation remain
pending. The shim stays in the TCB.

`CleanupCallResources.lean`, `LocateCloseResources.lean` and
`PreparedErrorResources.lean` derive native close/free argument preparation,
errno location/capture and decoder argument moves from the complete ELF.
The physical cleanup records select the later decoder footprint. Their actual
image instances execute descriptor closure and the ENOMEM return in twenty-eight
modeled steps, fstat-error cleanup in thirty, and mmap-error query/close/free
cleanup in thirty-four. Map release and its saved errno are also checked in a
twenty-eight-step suffix. Each path preserves the original represented-error IO
postcondition, caller frame and external world, with every-prefix safety and a
final-state witness. Current Linux images require 272 artifact reports.

Native close/free/errno/decoder/heartbeat/allocation ABI and bindings, live
availability, selected memory/stack/TLS and error-representation frame stability
remain explicit. Whole-constructor resource composition and the opaque FFI
interpretation remain pending. The existing tiny-header proof uses the added
`fetchH` word zero-extension decoder. Joining that header window to the mixed
fetched CPU is a remaining composition obligation. The shim stays in the TCB.

`HeaderCpu.lean` composes the existing ordinary and word-extension scalar
decoders at the checked header windows, retaining the previous fetched shim
CPU elsewhere. `HeaderSelectors.lean` proves the ordinary/tiny windows disjoint.
`HeaderCopyResources.lean` derives the original bounded header-copy inputs from
complete ELF slices and nine physical RAM/ownership resources. The current image
instances execute every positive header count from one through sixteen and reach
descriptor close in at most twenty-one modeled steps, preserving the exact copied
bytes and original `HeaderCopyResult` frame. Completion, every-prefix safety and
final-state witnesses run in that fixed composed CPU. Current Linux images require
296 artifact reports. The generic adapter reuses the existing copy statement and
keeps the emitted C instructions as fetched operations.

`HeaderCloseWindow.lean` proves that the existing successful close/IO suffix
keeps its original fetched CPU effects. `IOTarget.lean` and
`IOHeaderResources.lean` transport the previously realized physical IO suffix into
the composed CPU. Linked native allocation and heartbeat entries are proved
disjoint from every header window under relocation. Its twenty-step represented
IO-object return has completion, every-prefix safety and a final-state witness
in that CPU.

Joining the remaining nonheader native/resource builders into this composed CPU,
completing the whole physical constructor and connecting the opaque FFI
interpretation remain pending. Native ABI and physical resource assumptions remain explicit. The shim
stays in the TCB.

`HeaderScope.lean` proves that every selected header point lies in the checked
ELF constructor symbol. Excluding native overrides on C therefore preserves
every native action in the composed CPU. The suffix adapters retain the existing
external-object, heartbeat, class and close inputs, with their original successful
postconditions. `HeaderVexResources.lean` and `HeaderPrepareResources.lean` carry
physical pointer/header storage and native continuations. Their image instances
fetch the pointer store and bounded count, execute every positive header count
from one through sixteen, and continue through descriptor close, class load,
heartbeats, allocations, result stores, canary and original caller return. The
original represented mapping/IO result holds in at most sixty-two modeled steps,
with every-prefix safety and a final-state witness in the same composed CPU.
Current Linux images require 312 artifact reports.

Native ABI and finite availability, selected RAM and protected text, caller
stack/TLS and physical pointer/header resources remain explicit. Joining the
remaining constructor prefix and error paths into this CPU and connecting the
opaque FFI interpretation remain pending. The shim stays in the TCB.

`HeaderPrefixCpu.lean` derives unchanged constructor-prefix effects and preserves
selected external actions in the composed header CPU. `MmapHeaderInputs.lean`
and `MmapDispatchInputs.lean` derive both actual mmap outcomes from physical
resources in that CPU. The error adapters preserve allocation and heartbeat
bindings, original caller stack/TLS and the complete error IO return. The chosen
error footprint survives decoder publication and the original twenty-two-step
represented-error return. All three image-level paths have every-prefix safety
and final-state witnesses. Current Linux images require 340 artifact reports.

The normal gate checks the exact-flags shared shim and the recorded local795
daemon. Native ABI, finite availability, selected RAM/protected text, caller
stack/TLS and representation stability remain explicit. Whole-constructor
resource composition and the opaque FFI interpretation remain pending. A deployed
binary has not been captured. The shim stays in the TCB.

`HeaderOffsetCpu.lean`, `CleanupHeaderResources.lean` and `ErrorRouteHeader.lean`
derive unchanged effects for every emitted error route, descriptor close, errno
query/capture and map release in the composed CPU. Their ELF instances retain
the original represented-error postconditions in twenty-four through thirty-four
modeled steps. `MmapPhaseReturns.lean` joins physical continuations with mmap
classification. Its image-level instance derives the success and failure code
from the complete ELF and proves the original mapping-or-represented-error phase
result, every-prefix safety and final-state witnesses. The native binding bundles
contain ABI/address facts for the physical resources. Current Linux images require
365 artifact reports.

The code/ABI boundary retains the explicit native contracts, finite availability,
selected RAM/protected text, caller stack/TLS and error-footprint stability.
Whole-constructor prefix composition and the opaque FFI interpretation remain
pending. Tests cover the exact-flags shared shim and recorded local 795 daemon.
A deployed binary has not been captured. The shim stays in the TCB.

`PrefixInputs.lean` preserves the original physical fstat, malloc and map-storage
input records across the composed CPU. Their ELF factories derive the unchanged
prefix and native-entry effects. `MapInitReturns.lean` joins the actual size load,
zero pointer store, size store and branch to physical empty-file close or the
complete mmap phase. The image theorem proves the original initialized-map
result for both file sizes, every-prefix safety and final-state witnesses.
Current Linux images require 387 artifact reports.

The physical continuation carriers contain native ABI/binding facts and selected
storage resources. They use the existing Effects universe. Native contracts,
finite availability, selected RAM/protected text, caller stack/TLS and error
footprint stability remain explicit. Allocation/fstat/open/once composition and
the opaque FFI interpretation remain pending. Images cover the exact-flags shared
shim and recorded local 795 daemon, with no deployed capture. The shim stays in
the TCB.

`AllocationStatReturns.lean` joins native malloc and fstat outcomes with physical
continuations. The actual ELF instances execute the null-allocation ENOMEM close
path, successful allocation/storage initialization, fstat-error cleanup and the
successful mapping path. Both phases retain the original represented mapping or
error result, caller memory and external world, with every-prefix safety and
final-state witnesses. Current Linux images require 401 artifact reports.

Continuation carriers hold physical storage resources and native ABI/address
facts. Native contracts and finite availability, selected RAM/protected text,
caller stack/TLS and error-footprint stability remain explicit. Argument setup,
open/once/entry composition and the opaque FFI interpretation remain pending.
Only the exact-flags shared shim and recorded local 795 daemon are captured.
The shim stays in the TCB.

`StatPrepareRetarget.lean` transports the original two argument moves across the
composed CPU. The image theorem executes the actual descriptor/stat-buffer
preparation before the complete fstat, allocation, storage initialization and
mapping/error return. It retains the original represented result, caller memory
and external world, with every-prefix safety and final-state witnesses. Current
Linux images require 410 artifact reports.

The physical continuation carrier contains native ABI/address facts and selected
storage resources. Native contracts, finite availability, selected RAM/protected
text, caller stack/TLS and error-footprint stability remain explicit. Open/retry,
once/entry and the opaque FFI interpretation remain pending. Captures cover the
exact-flags shared shim and recorded local 795 daemon. The shim stays in the TCB.

`OpenRetarget.lean`, `OpenReturns.lean` and `EntryHeaderInputs.lean` compose the
whole fetched VEX constructor in one CPU. The ELF instance executes the entry,
warm/cold once outcomes, compiled initializer, string-tag preparation, open/EINTR
loop, fstat, malloc, empty/nonempty mapping and represented mapping/error IO
return. It preserves the selected original caller memory and the exact consumed
open-response index. Safety covers every reply stream. Completion and a final
state witness require a finite EINTR prefix. The normal gate requires 450
standard-axiom artifact reports for each current Linux image.

Continuation carriers contain selected physical/native resources. The checker
derives all C bytes, C targets and C-step equations. Once dispatch and resumption
retain their original native-only transition because the CPU is equal outside
the checked shim spans. Native ABI contracts, finite native availability, chosen
RAM, protected text, stack/TLS, error-footprint stability and mapping snapshot
conditions remain explicit. Runtime representation realization and the opaque
FFI interpretation remain pending. Captures cover the exact-flags shared shim
and recorded local 795 daemon. The C shim stays in the TCB.

`ConstructorRepresentation.lean` derives the existing accessor `Represents`
relation from a successful physical constructor return, logical snapshot equality,
descriptor-length agreement and the Linux signed-size bound. The representation
survives later writes that retain the external object, native storage and mapped
payload bytes. This supplies the constructor-to-accessor memory connection.
The logical interpretation of the opaque FFI value remains an explicit pending
boundary, and the C shim stays in the TCB.

`IOSuccess.lean` collects the existing IO suffix code, standard runtime,
caller and live-resource premises in `IOFinishInputs`. Its completion proof
instantiates the earlier twenty-step suffix with the existing selected-memory
handoff. The selected predicate has a checked equality to that earlier
inline predicate. Both compiled external allocation/wrapping paths then
continue through the actual heartbeat, IO allocation and normal return in
thirty-one VEX or thirty-two legacy C/runtime steps. The result contains
the nonnull external object, complete header/class words, saved file mapping
and original caller frame. The supplied per-result inputs contain physical
code/resource/ABI premises. Whole constructor entry/loading and the opaque
open/model FFI interpretation remain pending.


`PrefixSafety.lean` supplies finite-prefix safety for a world transition and
proves its equality to the existing CPU safety predicate. `OpenSafety.lean`
uses the checked retry blocks to prove safety for every prefix of every
Linux response stream. Its cursor proves that each retry takes an admitted
step. Finite interruption remains the completion condition in the existing
retry theorem.

`ElfGlobals.lean` checks the sized `map_once` and `map_class` objects against
the complete ELF symbol/string tables, writable load segment and BSS
zero-fill ranges. Each generated certificate constructs one finite memory
containing the entire current text and both initial zero words. The gate
also rejects incorrect global symbol/load indexes and addresses. Ordinary
ELF zero-fill behavior remains an explicit loader assumption. Caller stack,
TLS, heap resources and whole constructor composition remain pending.


`InitInputs.lean` collects the existing initializer's physical caller and
registration-runtime resources. `InitBytes.lean` derives every earlier
fragment from one complete thirty-nine-byte window and retains the external
world during the nine-step callback. `ElfInit.lean` supplies that window
from checked whole-ELF placement. Each artifact certificate checks the exact
callback, registration and global-store displacements and derives complete
initializer return, prefix safety and a final-state witness.

`OnceCallback.lean` composes the actual constructor CALL and the compiled
initializer between supplied native once dispatch and resumption. Native
pthread_once control/ABI behavior, finite dispatch and resumption, callback
resources and standard registration availability remain runtime premises.
Whole constructor entry composition and opaque FFI interpretation remain
pending. The shim stays in the TCB.


`ExternalAllocInputs.lean` retains the existing physical allocation and
wrapping premises. `ClassIOSuccess.lean` composes the exact linked class
load with both heartbeats, external wrapping, IO allocation and original
caller return in thirty-four VEX or thirty-six legacy C/runtime steps.
The legacy path grows selected ownership after the actual class spill and
protects that word across both runtime calls. `CloseIOSuccess.lean` adds
the actual descriptor argument move, CALL and supplied libc effects for
thirty-seven or thirty-nine steps. `IOFrame.lean` transports the original
selected caller memory through these stages. The complete result retains
the physical IO object, nonnull external payload, exact external header/class,
saved-header mapping and native mapping pointer. Existing finite runtime
availability and caller/code/resource premises remain explicit. Whole-entry
constructor composition and opaque FFI interpretation remain pending.


`HeaderIOSuccess.lean` composes every positive saved-header count from one
through sixteen with the complete close/allocation return in fifty-eight
VEX or sixty legacy C/runtime steps. `MapHeaderIOSuccess.lean` adds the
actual pointer store and min(size, sixteen) preparation for sixty-two or
sixty-four steps. Ownership grows after the native pointer and saved-header
stores, then projects the original caller frame. `MmapWorld.lean` executes
all six ABI argument moves, the mmap CALL, supplied Linux effects and both
actual result branches over the external world. Its outcome retains the
exact file bytes or positive errno, all returned registers and the selected
caller resources. The native entry is required to differ from the C return
PC. Existing libc availability and byte-model contracts remain supplied.
`PrefixSafety.lean` also composes safety through proved intermediate
boundaries and derives all prefixes from finite world completion.
Whole constructor entry/branch composition and opaque FFI interpretation
remain pending.


`ErrorIOInputs.lean` packages the existing nineteen-step error heartbeat,
allocator and caller-return premises. `ErrorFootprint.lean` instantiates the
existing decoder contract with a live error graph, its representation frame
proof and separation from the next C return word. Checked projections entail
the original error interpretation and decoder contract. The native ABI must
supply that footprint and frame proof. The selected memory set grows to
protect the graph through the existing heartbeat/allocator contracts.
`DecodeErrorIO.lean` executes the actual decoder CALL/publication and complete
error return in twenty-two C/runtime steps. `ErrorIORoutes.lean` adds the
actual open route for twenty-four steps and the saved-errno or ENOMEM routes
for twenty-five, with ENOMEM exactly twelve. The result retains the logical
error, complete IO error object and original selected caller frame. Native
representation/resource instantiation and whole-entry composition remain
pending.


`ErrorCleanupIO.lean` composes saved-errno argument preparation, native free,
descriptor close and errno capture through represented IO error returns.
`MmapPhase.lean` composes both actual mmap outcomes through original caller
return for both compiler layouts, preserving the exact file-byte or logical
error interpretation and selected caller memory. `MapInitWorld.lean` adds
the actual size load, NULL pointer store, size store and empty-file decision.
Empty files execute the complete close and success return. Positive files
continue through both mmap outcomes. Every native continuation supplies
physical code, ABI and resource inputs to previously checked C execution
proofs. Native resource realization, remaining constructor entry/fstat/malloc
composition and opaque FFI interpretation remain pending.


`MallocPhase.lean` proves the actual allocation argument, CALL, pointer save
and null decision, followed by either exact ENOMEM cleanup or the complete
initialized-map continuation. `FstatWorld.lean`, `FstatPhase.lean` and
`FstatPrepared.lean` compose the actual descriptor/stat-buffer moves, CALL,
size/error result decision and both complete return paths. `OpenPhase.lean`
adds every finite EINTR prefix and both terminal outcomes. Its descriptor
continuation retains both the saved descriptor and its ABI-significant low
AX bits. `OpenInitialPhase.lean` adds the first string-tag check and C-string
pointer preparation. Together these results cover the actual code after
pthread_once through the original represented IO return in both layouts.
Native code/resource factories, entry/once integration and the logical FFI
interpretation remain supplied or pending. The shim stays in the TCB.


`OnceNative.lean` restricts each supplied native dispatch/resumption step
to an address outside the supplied shim predicate. Its warm path returns a
represented registered class. Its cold path executes the complete checked
initializer before native resumption. The actual constructor CALL executes
in either case. `OpenPrologueInputs.lean` supplies the eleven fetched entry
instructions from physical stack, TLS and code resources. `Constructor.lean`
composes the complete entry, both once paths, every finite EINTR prefix and
all later C branches through the original represented IO return for both
layouts. These are conditional machine theorems. Actual full-ELF native
address-predicate and code/resource factory instantiation, logical runtime
representation and the opaque FFI interpretation remain pending. Native
pthread/libc effects, allocation progress and stable mapped bytes stay supplied.
`OpenPhase.lean` and `OpenInitialPhase.lean` additionally prove every finite
post-once execution prefix safe for every stream, including infinite EINTR.
The shim stays in the TCB.


`Constructor.lean` also proves whole-entry safety for every finite prefix
and every response stream, including infinite EINTR. A shared checked entry
lemma supplies the actual post-once state to completion and safety.
`WorldWitness.lean` derives an inhabited final state when every supplied
external action admits a successor for an established postcondition. This
property follows directly for the existing Linux open dispatcher from the
pinned effects semantics. The constructor witness retains the exact IO
mapping/error interpretation, original caller frame and consumed-response
index. Generic external dispatchers must separately supply the same
inhabitation property. The full-ELF address/resource realization and opaque
FFI connection remain pending. The shim stays in the TCB.


`ElfShimScope.lean` defines an ELF-backed exclusion predicate covering all
bytes of the eleven named shim functions, using the existing independent
full-ELF symbol checker. Both complete-ELF certificates prove every relocated sized
symbol span belongs to that predicate. `ElfPrologue.lean` derives all fifty-one
entry bytes from the loaded complete ELF. Its resources contain stack, TLS,
ownership and engine premises. The actual bytes and linked initializer/control
targets are checked separately. Entry completion and prefix safety follow.
`ConstructorDispatch.lean` proves that the complete mixed SIMD engine retains
ordinary scalar, branch, ENDBR64, scalar word-store and near-CALL effects.
The gate audits at least 149 artifact reports per image. Whole-constructor
physical factory and native ABI realization and the opaque FFI connection
remain pending. The shim stays in the TCB.


`ConstructorCpu.lean` binds the existing fetched engine, native effects and
external dispatcher. Its code equations derive from checked ELF C spans and
native selectors outside those spans. `MmapResources.lean` derives every
mmap C-step equation from that fixed instruction model. `ElfFragment.lean`
loads bounded internal instruction windows from each checked full-ELF symbol.
`ElfMmap.lean` derives all mmap argument/CALL/result bytes, linked target and
C-step equations from the complete ELF. It also derives native-entry/return
separation from the selector bindings. The supplied physical resources contain
native ABI contracts, available RAM/ownership/alignment and the descriptor's
byte model. They contain no C-byte, C-target or C-step equation premise.
Whole-constructor factory and runtime representation realization and the
opaque FFI connection remain pending. The shim stays in the TCB.


`ShimCpu.lean` binds the existing partial scalar decoder to the checked
thirty-nine-byte initializer window and the mixed scalar/SIMD decoder to
constructor code. `DecoderRanges.lean` proves the initializer selection and
relocation-preserving separation of the two code ranges. Both full-ELF
certificates check the concrete range ordering and bounds.
`InitResources.lean` derives the old initializer code equations from this
fixed dispatcher and the checked ELF scope. Its resources retain the native
class-registration contract, caller stack and class-slot RAM, ownership,
alignment and allocation availability. The new loaded initializer completion,
safety and final-state witness use these physical resources with every C byte,
linked target and C-step equation derived by the checker. Existing theorem
statements and spec definitions are preserved. The gate audits seventy-seven
artifact reports per complete image, including the fetched mmap argument,
CALL and both result branches. Whole-constructor factory realization, native
ABI/runtime representation and the opaque FFI interpretation remain pending.
The shim stays in the TCB.


`PrologueEngine.lean` and `PrologueResources.lean` derive all eleven
constructor-entry instruction equations from the fixed scalar/mixed CPU and
loaded complete ELF. Their physical resources contain stack/TLS and ownership
premises. The old C-byte, C-target and C-step fields are derived separately.
`MmapShim.lean` executes the mmap argument/CALL/result block in that same CPU.
`OnceResources.lean` derives the actual once CALL and initializer callback
bytes and instructions from both checked ELF symbols. Native dispatch and
resumption start outside all eleven checked C spans. The cold callback executes
the compiled initializer and stores the represented class. The warm outcome
retains the registered class. The supplied native once contract, registration
ABI, physical callback resources, code preservation and finite native
availability remain assumptions. Both complete images have checked completion,
every-prefix safety and final-state witnesses for the entry, mmap and once
blocks. Once's witness requires inhabited external actions. The gate audits
at least 149 artifact reports per image. Remaining constructor resource
factories, native ABI/runtime representation and opaque FFI interpretation
remain pending. The shim stays in the TCB.


`ElfConstructorEntry.lean` composes the actual prologue and both native
once outcomes in the fixed fetched CPU. Full-text preservation after the entry
stores follows from selected code ownership. The checked prefix reaches the
post-once boundary at entry+56, retaining the original saved caller, the
registered class and the external world. Both complete ELF images carry
completion, every-prefix safety and an inhabited final-state witness. The
native once and registration ABI, physical callback resources, protected RAM
and finite native availability remain explicit. Later constructor resource
factories and the opaque FFI interpretation remain pending. The shim stays in
the TCB.


`OpenEngine.lean`, `ElfOpenRetry.lean` and `ElfOpenInitial.lean` derive the
post-once string-tag preparation and complete Linux open/EINTR loop from the
same fetched CPU and checked whole-ELF windows. Physical open/errno resources
supply native ABI contracts, live readable memory, protected code and path
bytes, stack alignment and finite native availability. The builders derive
C bytes, call targets, every C-step equation and call/query separation.
The dispatcher uses the existing Linux response-stream model. Every finite
EINTR prefix reaches its precise terminal descriptor/error result with the
consumed-response index and original selected frame. Every finite execution
prefix remains safe for arbitrary streams, including infinite EINTR.
The existing external-effects semantics supplies an actual final-state witness
for responsive completion. The first-attempt preparation also has an inhabited
CPU-state witness. The gate requires at least 149 artifact reports per complete image.
Later constructor resource factories and the opaque FFI interpretation remain
pending. The shim stays in the TCB.


## Complete string output

`MochiMread.StringComplete` proves the full 148-byte `put_str` helper for any
finite NUL-terminated source with nonzero preceding bytes. It composes every
source iteration, exact pending-buffer store, arbitrary positive partial-write
retry, real zero/errno exit and System V return. The physical 64 KiB output buffer
is fully mapped and disjoint from selected source, code and return-stack bytes.
The input length has no fixed bound. Returning observations over stdout and the
exact pending buffer refine the unchanged `R2.Read.put` operation, and the UTF-8
projection refines `R2.Read.putS`.

The scalar extension retains all prior successful CPU and world postconditions,
with existing scalar and division effects proved equal. Both extra R9-byte TEST
sites select the pinned Kraken operation from their current loaded bytes.
The whole-ELF certificate includes loaded completion, every-prefix safety,
final-state witnesses, byte and UTF-8 output refinements, and caller framing.
The reader gate requires 1146 standard-axiom library reports and 146 ELF reports.
It independently parses forty string instructions, rejects 123 branch-condition
mutants and 46 operand, target or syscall mutants, and rejects a changed
whole-ELF exit opcode. All 123 earlier ELF theorem headers are retained.

Hardware/model fidelity, admitted Linux ABI configuration, stable ordinary RAM,
exclusive output streams, absence of fatal signals and finite kernel-call
completion remain explicit. Full reader commands, remaining syscall and error
effects, inflate, Darwin and opaque shim FFI interpretation remain pending.
Both C components are in the TCB.


## Complete numeric output

`MochiMread.NumberComplete` proves the full 270-byte `put_u64` for every UInt64
argument and every initial pending length from zero through 65536. It composes
the actual RBX save, counter and scratch initialization, every reciprocal-MUL
digit iteration, exact scratch representation, descending source traversal,
pending-buffer stores, arbitrary positive partial writes, real zero/errno exit,
and the actual POP/RET restoring the original caller. The twenty-byte scratch
bound is derived from the complete native argument range.

The proof derives each stage invariant from initial mapped RAM and explicit
stage permissions. Every finite CPU/kernel prefix is safe and a final result is
inhabited. Every returning observation over stdout plus the exact pending buffer
refines unchanged `R2.Read.putS (toString argument.toNat)`. Selected original RAM,
vectors and the complete System V caller frame are retained.

The reader gate checks 1146 standard-axiom library reports and 146 whole-ELF
reports. It independently parses all 63 numeric instruction boundaries, rejects
107 alternate branch conditions and 70 operand, target, return or syscall
mutations, and rejects a changed whole-ELF MUL operand. All 135 preceding reader
ELF theorem headers are retained exactly. Together with the earlier reader
helpers, it quotes 1296 bytes and checks 346 instruction rows. The complete
Kraken gate checks 2466 library reports, two 450-report mmap ELF audits and 2940
branch-condition mutants.

Assumptions include fidelity of the pinned machine model and Linux ABI,
admitted execution configuration and canonical syscall PCs, stable ordinary
mapped executable/data RAM with the declared readable/writable regions and
separations, exclusive output streams, absence of fatal signals and finite
kernel-call completion. The ELF captures are local builds. Complete reader
commands, remaining syscall/error effects, inflate, Darwin, deployed capture and
opaque shim FFI interpretation remain pending. Both C components are in the TCB.

### Admitted escaped spans in the raw-syscall reader

`SpanProjection.lean` proves that the 189-byte `span_of.part.0` returns the
unchanged `R2.Read.spanAt` result for an escaped cell whose mapped table has a
valid count and contains its selected row. All 47 native steps are included,
with three actual word CALLs and RETs, both output stores, the complete native
flag result, original caller and vector frames and selected original RAM.
The cell windows and no-wrap arithmetic follow from those initial mapped bytes
and row bounds. Every finite CPU prefix is safe and a final result is inhabited.

`SpanBitReset.lean` models the emitted register-only `BTR RDX,63`. It clears
bit63 and puts the prior bit in CF. OF, SF, AF and PF range over every undefined
value. Current Intel specifies that ZF is preserved. The model conservatively
allows either ZF value, and every proved postcondition covers both outcomes. `SpanCpu.lean` selects this decoded effect after the original
scalar dispatcher rejects it. The Intel instruction-model fidelity and stable
ordinary mapped memory with the declared separations remain assumed. The model
uses the current Intel instruction reference. The initial note used an older
description that included ZF among the undefined flags. The conservative model
definition and every theorem statement are retained. A private specialization
check also verifies the preserved-ZF case. [Intel BTR reference](https://intel.github.io/SDM/instruction/BTR.html)

The whole-ELF facts cover placement, simultaneous code/helper loading, the
linked helper target, admitted-row refinement, prefix safety and a final
witness. All 146 earlier ELF theorem headers are retained. Independent objdump
checks cover 47 instruction boundaries and reject 105 branch-condition changes
and 26 changed operand, address, return, target or BTR fields. A changed BTR
opcode in the whole ELF is rejected by the span byte certificate. Complete commands, inflate, Darwin, deployed capture and opaque shim FFI
interpretation remain pending. Both C components remain
in the TCB.

### Fixed damaged-table diagnostics

`ErrorDamagedProjection.lean` composes the 19-byte `damaged` wrapper, the
nine-byte `die` wrapper and the fixed-string path in the 152-byte `die3`. Both wrapper CALLs, all three prologue PUSH instructions and the actual
flush, string and newline CALLs use their emitted return words. The flush proof
establishes preservation of R8 from the native instructions, which retains the
first message pointer across that call. The string proof carries every mapped
buffer byte through its return, supplying the following newline store.

The stderr loop handles arbitrary positive partial writes. Status-4 completion
retains logical stdout and writes the exact unchanged `R2.Read.damagedMsg`
plus a newline. Zero and errno replies exit with status 3 and the exact prefix
already emitted on stdout or stderr. Every finite CPU/kernel prefix is safe,
and the complete execution has an inhabited final result. `damaged_native_spec`
relates a status-4 completion to the unchanged `R2.Read.damaged` action.

Resources declare the original readable/writable stack, selected RAM, initial
buffer/count relation, byte separation and admitted Linux syscalls. The wrapper
resource predicate includes the explicit two-CALL return-word stores computed
from initial RAM. The proof executes both CALLs before using that predicate.
The prologue resource adapter derives all later resources from the original
RAM with its deterministic register projection. The original-RAM and complete
table-caller corollaries below discharge these wrapper and caller resources.

`ErrorDecoder.lean` adds the emitted MOVSXD form to the existing decoder.
`ErrorWorld.lean` extends explicitly unsupported CPU effects and preserves all
established successful CPU effects and Linux transitions. PUSH and MOVSXD use
the pinned Kraken instruction effects. Hardware fidelity, System V and Linux
ABI behavior, stable ordinary RAM, exclusive stream ownership, finite kernel
calls and freedom from fatal signals remain explicit assumptions.

The whole-ELF facts check all three sized functions, their linked helper
addresses and the 54-byte NUL-terminated diagnostic in its file-backed
read-only segment. Execution statements retain the declared physical resource
bundles. Independent objdump checks cover 53 additional instructions and reject
123 alternate branch conditions. Seventy register, address, immediate, target
and syscall mutations are rejected, together with four whole-ELF mutations.
The first rejected theorem is checked for each altered code or message quote.
Rejected files contribute zero axiom reports.

Complete commands, remaining error/syscall cases, inflate, Darwin, deployed
capture and the opaque shim FFI interpretation remain pending. Both C
components remain in the TCB.

### Complete mapped-table caller paths

`ErrorFlatDamaged.lean` derives the diagnostic wrapper's two return-word
stores from resources stated over original RAM. `ErrorRowsCompleteWorld.lean`
and `ErrorCountCompleteWorld.lean` compose all native `rows` and `need_count`
branches with this handler. Every mapped table at positive row width follows
the unchanged `R2.Read.rows` action, including short files and malformed counts.
The void count validator preserves the unchanged width-one validation action.

`SpanErrorWholeWorld.lean` covers every escaped mapped span. Both short-file
guards, the long-table count guard and the selected-row guard execute their
actual branches and CALLs through the complete fixed diagnostic. Valid rows
execute the three word CALLs, both output stores, BTR and RET. The result
retains the unchanged `R2.Read.spanAt` action and the caller/RAM/vector frame.
All finite CPU/Linux prefixes are safe and every admitted input has an
inhabited native return or diagnostic outcome. Status-4 diagnostic completion
matches the old error and its message. I/O failure has the explicitly modeled
status-3 result with the exact emitted prefix.

The physical premises declare mapped bytes, readable stack words, writable
output slots, initial buffer/count relation, ownership, byte separation,
exclusive streams and admitted finite kernel transitions. Resource transport
requires the preserved stack pointer while deriving the effects of the
callers' scratch-register changes and return-word writes. It introduces no
specification or theorem-header change. `SpanErrorCpu.lean` combines the
established error engine with the existing conservative BTR effect and proves
that every earlier error-engine transition remains admitted. Hardware/model
fidelity, System V/Linux ABI, stable ordinary RAM and freedom from fatal
signals remain assumptions. The BTR effect still covers both ZF values.

Whole-ELF contracts use the quoted text load for the caller code and check
all three backward diagnostic targets. Existing instruction/operand/branch
and whole-ELF mutation checks are retained. Complete commands, remaining
error/syscall cases, opaque shim FFI interpretation, deployed capture,
inflate and Darwin remain pending. Both C components are in the TCB.


### Complete line intervals and initial slice paths

`LineErrorWholeWorld.lean` composes every admitted `line_of` interval with
its native caller return or the complete reversed-interval diagnostic. Both
word CALLs, the comparison, output stores and RET retain the unchanged
`R2.Read.lineOf` action and selected caller RAM. `LineErrorBounds.lean`
derives the existing address bound from the old five-cell count guard, an
in-range row and a mapping shorter than 2^64 bytes. Every finite CPU/Linux
prefix is safe and each admitted input has an inhabited final result.

`PutSliceDamageWorld.lean` executes the four native register-save PUSHs,
both bounds guards and the actual diagnostic CALL for every malformed
slice. Its resource bundle states the original five readable stack words
and original-RAM diagnostic resources. `PutSliceDamageSpec.lean` retains
the unchanged `R2.Read.putSlice` error action. Status 4 preserves logical
stdout and the exact fixed diagnostic. The modeled status-3 I/O failure
retains its exact emitted prefix.

`PutSliceZeroComplete.lean` executes all 27 instructions from the native
slice entry through RET for an admitted empty slice with the existing touched
counter at most 262143. It needs four register-save words and the original
caller return word. The proof derives all four saved words, the exact counter
load, ADD-zero flags and store, the zero-length branches, four POPs and RET.
The store of the loaded word preserves the whole memory. The resulting
caller frame retains selected original RAM and vector registers.
`PutSliceZeroWorld.lean` matches the unchanged successful empty `putSlice`
action while preserving the live output world and proving all-prefix safety
and an inhabited native caller return.

The whole-ELF contracts quote the complete 837-byte slice function, derive
its caller bytes from the checked text load and check the actual diagnostic
target. Independent objdump checks cover the 28 instructions used by the
malformed and admitted empty paths. They reject 90 altered branch conditions,
28 altered instruction rows and a whole-ELF counter-store mutation. All
207 preceding ELF theorem headers are retained.

Physical mapping, stack, counter, ownership and separation premises remain
explicit. Hardware/model fidelity, the System V/Linux ABI, stable ordinary
RAM, exclusive output streams, finite kernel calls and freedom from fatal
signals remain assumptions. Successful nonempty slices, empty slices that
trigger mapping maintenance, complete commands, remaining errors/syscalls,
opaque shim FFI interpretation, deployed capture, inflate and Darwin remain
pending. Both C components are in the TCB.

### Complete bounded positive buffered slices

`PutSliceSmallSpec.lean` proves the complete emitted `put_slice.isra.0`
caller return for positive lengths up to 32767 when pending size plus length
is at most 65536 and touched count plus length is at most 262143. The actual
four PUSHs, both bounds guards, source LEA, touched-counter load/ADD/store,
capacity CMOV, every byte-loop instruction, pending-count store, four POPs
and RET execute from resources stated over original RAM. A full buffer on
return is included.

The returned physical buffer is exactly the old pending bytes followed by
the old byte-array extraction. The touched and pending count words have
their exact nonwrapping sums. The proof retains selected original RAM, all
saved words, the System V caller frame and vector registers. Live stdout
followed by the represented pending bytes realizes the existing
`R2.Read.putSlice` action. All finite native prefixes are safe and a complete
return is inhabited.

The proof reuses the existing word-store and byte-array fragment lemmas.
It introduces 108 standard-axiom library reports over 31 modules. Whole-ELF
loaded-memory completion, safety, witnesses and old-action refinements retain
all 227 preceding ELF theorem headers. Independent objdump checks at this milestone cover
all 50 instructions used by the proved slice paths and reject 135 branch
condition changes, 51 instruction/operand changes and counter-store and
conditional-move whole-ELF mutations.

Original mappings, readable/writable stack and buffer, represented pending
bytes, ownership and separation remain explicit premises. Hardware/model
fidelity, System V/Linux ABI, stable ordinary RAM and exclusive streams remain
assumptions. Captures are local. Large direct writes, mapping maintenance, complete
commands, remaining errors/syscalls, opaque shim FFI interpretation, deployed capture, inflate
and Darwin remain pending. Both C components are in the TCB.

### Bounded positive slices with inline flushing

`PutSliceBufferedComplete.lean` proves the complete emitted
`put_slice.isra.0` for every positive length through 32767 and every
represented pending-buffer size through 65536, under the existing source
bounds and touched count plus length at most 262143. The actual native
entry, capacity calculations, byte copies, pending-count stores, inline
write loop, four POPs and RET execute from original physical resources.
Buffers already full at entry and buffers that fill during the call are
included. Every positive partial write advances the exact output prefix.
Zero progress and write errors follow the native exit_group(3) path.

Successful native stdout followed by the represented pending bytes equals
the unchanged `R2.Read.putSlice` action. The returned pending size is at
most 65536. Selected original RAM, saved words, the System V caller frame,
vector registers and the exact nonwrapping touched-counter sum are retained.
Every finite native prefix is safe and a complete result is inhabited.
The I/O-failure result gives the exact prefix of the old logical output.

The mapped source is separated from the pending-count word updated between
the two copies. Original mappings, readable/writable stack and buffer,
represented pending bytes, ownership and separation are explicit premises.
Hardware/model fidelity, System V/Linux ABI, stable ordinary RAM,
exclusive streams and finite kernel calls are assumptions. Captures are
local. Both C components are in the TCB.

This extension adds 167 standard-axiom library reports over 55 modules.
The reader gate requires 1956 library reports and 244 whole-ELF reports,
with all 233 preceding ELF theorem headers retained. The same 837-byte
function quote has 79 selected instruction ASTs checked against objdump,
228 rejected branch-condition changes and 80 rejected instruction/operand
changes. All 19 whole-ELF mutation cases are required, including the inline
write opcode and post-flush conditional move. Large direct writes, mapping
maintenance, complete commands, other errors/syscalls, the opaque shim FFI
interpretation, deployed capture, inflate and Darwin remain pending.

### Bounded direct mapped-source slices

`WidePutSliceLargeComplete.lean` proves the complete emitted slice for
lengths 32768 through 262143, every represented pending size through
65536 and touched count plus length at most 262143. The mapped source is
separated from the pending-count word. The actual entry includes four
PUSHs, source bounds and length guards, touched-counter read/ADD/store,
empty or nonempty pending flushing, immediate pending-count clear, direct
mapped-source writes, every positive partial reply, four POPs and RET.

Success returns an empty physical pending buffer and the exact updated
counter, preserves selected original RAM and the caller/vector frame,
and equals the existing `R2.Read.putSlice` action. Zero progress and
write errors take the actual status-three exit with exactly the emitted
prefix of the old logical output. Every finite prefix is safe and a
complete result is inhabited.

The larger-request Linux output relation accepts writes through 262144
bytes. This covers the reader's maximum chunk size. An explicit theorem
admits a full successful write for every readable request in this range.
The relation includes all earlier transitions and agrees exactly with the
earlier relation when the requested count is at most 65536. That earlier
limit suffices for the buffered-slice paths. The direct proof uses the
larger-request relation for both its success and failure cases.

This extension adds 161 standard-axiom reports in 43 modules and three
loaded ELF contracts. The reader gate requires 3652 library and 340
whole-ELF reports, retaining all 244 preceding theorem headers. The same
837-byte quote checks 117 selected objdump ASTs, 367 slice branch changes,
118 slice instruction/operand changes and six slice whole-ELF mutations.
All 21 whole-ELF mutation cases are required.

Mapped resources, readable/writable stack and buffer, ownership and
separation, hardware/model fidelity, System V/Linux ABI, stable ordinary
RAM, exclusive streams and finite kernel calls are explicit premises.
Captures are local. Both C components are in the TCB. Mapping
maintenance, lengths starting at 262144, full commands, remaining
syscalls/errors, opaque FFI, deployed capture, inflate and Darwin proofs
continue.

### Native cache-advice maintenance

`AdviceDispatchComplete.lean` proves the actual function entry through
its positive-body dispatch at offset 235, including either touched-counter
guard outcome and the entire optional mapping-advice loop. It derives the
source pointer and length, executes all four PUSHs and every descriptor
load, visits each represented mapping and resets the counter after advice.
The physical counter is bounded by 262143 at completion. The live source,
stack, caller registers awaiting POPs, vector state and output streams are
preserved. Scratch registers can change during advice. Every finite prefix
is safe and completion is inhabited. The standalone tick and advice entry
points have the same checked completion guarantees.

The Linux syscall extension covers raw syscall 28 with
`MADV_DONTNEED=4`, every successful return and every errno 1..4095. It
contains every preceding output transition and agrees with that relation
at every other syscall number. Ordinary memory stability across advisory
calls is an explicit OS fidelity assumption. The represented descriptors
must describe read-only mappings with immutable backing files and no
private dirty pages. The model abstracts page-cache eviction and later
faults while preserving the ordinary bytes observed by the program.
Descriptor readability after the initial native saves and counter store,
at most 24 opened entries, finite admitted kernel calls and the established
hardware/System V assumptions remain explicit premises.

This extension adds 94 standard-axiom library reports in 33 modules and
nine loaded-ELF contracts, including the original function entry. The gate
requires 3652 reader library and 340 reader ELF reports. The same 837-byte
quote checks 133 selected objdump ASTs, 397 slice branch changes and 134
slice instruction changes. It also rejects a changed advisory syscall
opcode. All 22 whole-ELF mutation cases are required. The original 247 ELF
theorem headers remain exact.

Complete positive output-body and return composition after maintenance is
proved in the following extension. Lengths starting at 262144, full commands,
opaque FFI, deployed capture, inflate and Darwin proofs continue. Captures are local. Both C components
remain in the TCB.

### Complete positive slices with cache maintenance

`BufferedAdvicePositive.lean` proves the complete original `put_slice`
for positive lengths 1..262143, every represented pending-buffer size
through 65536 and every initial touched counter through 262143. Both native
touched-counter branches and all optional advice iterations run before
the output strategy. The proof includes fitting copies, a full-buffer
flush followed by a copy, overflowing buffers with two copies, direct
writes, every positive partial write, exact exit-3 prefixes and the four
POPs and RET. Successful stdout together with the represented pending
bytes equals unchanged `R2.Read.putSlice`. Original retained RAM, saved
callee registers, vectors and the physical count/counter words satisfy
the complete return contract.

New input and result predicates equal their unchanged preceding
predicates under the preceding sum bound. The physical touched counter
is the exact native sum when it is at most 262143 and zero after
maintenance. Intermediate live-register frames retain the fields needed
by the actual saved-register restoration. The canonical-code wrappers
derive all syscall admissions from legal SYSCALL mode, the canonical code
span and canonical LSTAR. The fixed-address ELF contracts discharge that
code-span bound with kernel evaluation.

The immutable read-only backing, no private dirty pages, readable
post-save/store descriptor table, at most 24 represented mappings,
finite kernel calls, source/count/stack and destination separation,
exclusive streams and existing hardware/System V/Linux fidelity premises
remain explicit. OS write failures retain the exact logical-output
prefix and status 3.

This extension adds 147 standard-axiom reports in 49 modules and six
loaded-ELF completion, safety and witness contracts. The reader gate
requires 3652 library and 340 ELF reports. All 256 preceding ELF theorem
headers remain exact. The same 837-byte quote, 133 selected AST rows,
397 slice branch negatives, 134 instruction negatives and 22 whole-ELF
mutants remain required.

Repeated chunks for lengths starting at 262144 are proved in the following
extension. Full reader commands, opaque FFI adequacy, deployed capture,
inflate and Darwin remain pending.
Captures are local. Both C components are in the TCB.

### Complete repeated-chunk slice output

`ChunkOriginalComplete.lean` proves the original `put_slice` entry for
lengths starting at 262144 through its pending-buffer flush, physical
count clear, repeated native chunks, cache maintenance and four POPs and
RET. Each chunk is the actual unsigned minimum of the remaining length
and 262144. Every partial write, advice reply and loop backedge is covered.
Successful output refines unchanged `R2.Read.putSlice`. Native write
failure retains the exact prefix of pending bytes followed by the selected
source bytes, stderr and status 3.

The return contains the actual native touched counter and proves its bound
of 262143. Its closed-form remainder is pending. Descriptor readability
is required after every touched-counter overwrite on the actual RAM after
the prologue and count clear. Repeated stores collapse to a single overwrite,
preserving code, source, caller slots and every retained address outside
the counter. Stable read-only immutable backing, no private dirty pages,
at most 24 mappings, finite Linux completion, source/count/counter/stack
separation, exclusive streams and hardware/System V/Linux fidelity remain
explicit assumptions. Canonical code, legal mode and LSTAR derive the
five syscall admissions.

This extension adds 258 standard-axiom reports in 65 modules and six
loaded-ELF completion, safety and witness contracts. The reader requires
2616 library reports and 268 ELF reports, with all 262 preceding ELF
theorem headers retained. The original 837-byte quote is checked at all
204 instruction boundaries, with 580 branch-condition negatives, 205
instruction negatives and 25 whole-ELF mutants.

Full reader commands, text conversion, opaque FFI adequacy, deployed
capture, inflate and Darwin remain pending. Captures are local. Both C
components remain in the TCB.

### Native text entry and byte encoding

The captured 447-byte `put_text` has 109 checked instruction boundaries.
`TextCpu` extends the existing engines with the register BT, byte SHR and
32-bit OR forms used by this function. The BT model copies RDI bit 62 to
CF, retains ZF and permits every value of the other arithmetic flags.
The existing instruction engines retain their preceding execution proofs.

The original packed raw-cell path reaches its actual slice tail call in
21 instructions, restores the caller saves and supplies arguments equal
to the unchanged `R2.Read.putText` action. Within the conversion loop,
the original byte load and signed-byte branch select the five-instruction
ASCII path or the extended-byte path. Every byte completes this encoding
block within 13 instructions and establishes one unchanged `latin1` fold
step, represented output bytes, the exact physical count and protected
RAM. Register/vector frames and advisory-world completion, finite-prefix
safety and result witnesses are proved. The source, stack, code, count and
destination ownership/separation premises remain explicit. The encoding
block admits an initial represented count through 65534.

The additional 60 modules contribute 581 standard-axiom reports. The reader
gate requires 3652 library reports and 340 whole-ELF reports. It checks every
text instruction against objdump, rejects 274 branch alternatives, 109
instruction replacements, four BT operand changes and ten changed ELFs.
Header comparison covers the prior 268 ELF theorem statements. A finite
`Fin 256` kernel decision proves the leading-word identity.

Captures are local. Full-function text loop composition, inline writes and
advice, escaped-cell dispatch, caller return, full reader commands, opaque
FFI adequacy, deployed-image confirmation, inflate and Darwin remain pending.
Both C components are in the TCB. Hardware/System V fidelity and the
memory/OS premises documented above remain assumptions.

## Native text capacity and inline flush

The original five-instruction capacity check selects the encoding body at pending
sizes through 65,534 and the inline flush at sizes 65,535 and 65,536. A non-flushing
iteration refines one unchanged Latin decoder step within 21 instructions, retaining
the represented bytes, physical count, source/end-pointer condition and owned RAM.
The four-instruction epilogue restores RBX and RBP and returns through the stored
caller address.

The original inline flush handles every represented positive pending size through
65,536 and every admitted write reply. Positive partial writes decrease the native
remaining count and emit the exact corresponding prefix. A complete write reaches
the real encoding body with RDX zero and RCX one. RAM retains its original contents
through the flush, and the following byte insertion publishes the physical count.
Zero and errno replies execute the original status-three exit path after the exact
emitted stdout prefix. Stderr retains its initial contents. Completion, finite-prefix
safety and inhabited final witnesses hold for the loaded ELF bytes.

The addition supplies 18 modules, 44 standard-axiom reports and three loaded-ELF
contracts. The gate requires 3,652 reader library reports and 340 reader ELF reports.
All 281 preceding ELF declarations are retained verbatim. Source/pending readability,
ordinary writable output slots, ownership/separation, finite admitted kernel replies
and hardware/System V/Linux fidelity are explicit premises. The complete streaming
loop, entry and advisory path, escaped-span dispatch and caller composition remain
pending. The captures are local, and both C components remain in the TCB.

## Complete native Latin streaming body and caller return

The original code from `put_text+216` processes a nonempty represented source
through every capacity branch, byte encoding, pointer test and inline flush,
then executes the original stack release, saved-register pops and caller return.
Every pending size from zero through 65,536 is covered. The proof includes
repeated flushes and every positive partial, zero and errno write reply.

On success, emitted stdout plus represented pending bytes equals the initial
logical output followed by the unchanged `R2.Read.latin1` decoder. Stderr retains
its initial contents. The native return restores the saved RBX and RBP words,
advances scratch RSP by 40 bytes, preserves the other callee-saved registers and
vectors, and retains the selected caller RAM. Status-three termination has an
exact stdout prefix of the same expected decoder output. Loaded-ELF completion,
finite-prefix safety and inhabited final witnesses are proved.

The addition supplies 16 modules, 45 standard-axiom reports and three loaded-ELF
contracts. The gate requires 3,652 reader library reports and 340 reader ELF
reports. All 284 preceding ELF declarations are retained verbatim. The source
size is below 2^64. Source, code and save-word ownership/readability, ordinary
writable output/count slots, the stored caller return address, finite admitted
kernel replies and hardware/System V/Linux fidelity are explicit premises.
Function entry and cache advice, escaped-span dispatch, the empty-source bypass,
full commands, opaque FFI adequacy, deployed capture, inflate and Darwin remain
pending. Captures remain local, and both C components remain in the TCB.

## Complete native admitted Latin spans

The original admitted Latin path from `put_text+62` now runs both source bounds,
the touched-byte counter update, either threshold branch, the entire opened-table
cache-advice loop, source setup, the empty-input bypass or full streaming body,
and the actual caller POP/RET. Every represented pending size through 65,536,
byte encoding, repeated flush and partial, zero or errno write reply is covered.
Success output plus represented pending bytes equals the initial logical prefix
followed by the unchanged `R2.Read.latin1` decoder. Status-three failures emit an
exact expected-output prefix. Saved registers, vectors and selected caller RAM
are framed. The touched counter finishes at most 262,143.

The advice proof uses the existing physical opened-table representation at its
exact shared global addresses. Empty tables and every represented descriptor
are covered, including all admitted madvise successes and errors. Each rejected
source bound reaches the actual damaged-table call and agrees with the old
guarded text action. Completion, finite-prefix safety and inhabited final
witnesses are proved for the admitted path, including its empty-source return.

The addition supplies 41 modules, 95 standard-axiom reports and six loaded-ELF
contracts. The gate requires 3,652 reader library reports and 340 reader ELF
reports. All 287 preceding ELF declarations are retained verbatim. Premises give
the exact readable represented source length, non-wrapping source extent,
ordinary writable represented buffer/count/stack slots, selected byte ownership
and separation, at most 24 readable mapping descriptors, stored caller saves
and return, finite hardware-admitted kernel replies and hardware/System V/Linux
fidelity. Both code premises in the loaded whole-span contracts derive from the
ELF image. Packed and escaped entry, malformed-span diagnostic composition,
full commands, opaque FFI adequacy, deployed capture, inflate and Darwin remain
pending. Captures remain local, and both C components remain in the TCB.

## Complete native admitted Latin text entries

Both admitted Latin entries now run from the original `put_text` entry through
the actual caller return. The packed path establishes the original bit fields
and scratch stores. The escaped path executes its actual E8, the complete
47-instruction span callee, its returned words and the encoding branch. Its
59-instruction entry and decoder composition also covers the raw encoding
selection. Both Latin paths then execute the source bounds, touched counter,
complete opened-table advice, empty-input return or complete streaming body,
and original POP/RET. Every pending size through 65,536, encoding and capacity
branch, repeated flush and partial, zero or errno reply is covered. Success
output plus represented pending equals the initial logical prefix followed by
the unchanged `R2.Read.latin1` result. Status-three failures emit an exact
expected-output prefix. The original caller stack advances by eight, with
actual saved RBX/RBP, the other callee saves, vectors and selected RAM framed.

The native packed and escaped spans agree with the unchanged `spanAt` action.
Explicit represented-object size and extracted-byte equality make the existing
`putText` action equal `put (latin1 bytes)`. Escaped heap resources are stated
before the callee writes its two actual scratch results. Its native memory
frame transfers the source, globals, pending bytes, writable slots and opened
descriptors. Actual prologue and CALL stores establish and retain both saved
registers and the incoming return word. The body owner protects the epilogue
words and restricts to the original retained bytes on return. Arbitrary native
flag outcomes are covered. Completion, every finite-prefix safety and inhabited
final witnesses are proved.

The addition supplies 35 modules, 81 standard-axiom reports and ten loaded-ELF
contracts. The gate requires 3,652 reader library reports and 340 reader ELF
reports. Every preceding 293 ELF declaration is retained verbatim. The text,
span and word-helper code premises derive from the same checked ELF loads,
including their linked symbol placements and relative native call targets.
Premises retain readable represented source and non-wrapping extent, ordinary
writable buffer/count/scratch slots, selected ownership and separation, the
shared mapping representation with at most 24 descriptors, valid admitted
escaped rows, the actual incoming return word and finite hardware-admitted
kernel replies. Hardware, System V and Linux fidelity remain assumptions.
Complete commands,
opaque FFI adequacy, deployed capture, inflate and Darwin remain pending.
Captures remain local, and both C components remain in the TCB.

## Complete native admitted raw text entries

The original packed and escaped raw `put_text` entries now compose through
all admitted slice strategies and the actual caller return. Empty input
preserves every represented pending byte. Positive lengths use buffered,
direct or repeated-chunk output, with all pending sizes through 65,536,
complete opened-table maintenance and every finite admitted partial, zero
or errno reply. The escaped path executes its actual CALL, full span callee,
returned-word loads, encoding branch and seven-instruction restored tail
transfer. Its two actual decoded output words and saved RBX/RBP words provide
the four writable slice save slots. Selected heap frames transfer the initial
object, counter, count, pending bytes and owned descriptor reads through the
span and the four real slice PUSH stores.

Successful output plus represented pending equals the unchanged `R2.Read.putText`
action on the initial logical output prefix. The touched counter is bounded
through 262,143, the original caller stack advances by eight, and callee saves,
vectors and selected RAM are framed. Status-three failures emit an exact prefix
of the pending bytes followed by the selected old object slice, with stderr
retained. Completion, every finite-prefix safety and inhabited final witnesses
are proved for every admitted path. The existing spec definitions and theorem
statements retain their meanings.

The addition supplies 22 modules, 56 standard-axiom reports and 21 loaded-ELF
contracts. The reader gate requires 3,652 library reports and 340 reader ELF
reports. All preceding 303 complete ELF theorem declarations are retained.
The initial text, span and word-helper code premises derive from checked ELF
loads, symbol placements and native relative targets. Source and object
representation, readable mapped bytes, nonwrapping source bounds, writable
stack and buffer words, ownership and separation, valid escaped rows, the
actual incoming return word, at most 24 represented mappings and finite
hardware-admitted replies remain explicit. Hardware, System V, Linux and
machine-model fidelity remain assumptions.

Complete command boundaries, opaque FFI adequacy,
deployed capture, inflate and Darwin remain pending. Captures remain local,
and both C components remain in the TCB.

## Complete native escaped and Latin source diagnostics

The original escaped text entry now covers valid returns and every short-table,
malformed-count and invalid-row diagnostic. The packed and escaped Latin and raw entries
also compose through both object-source rejection guards and the complete fixed
native diagnostic. Every rejected span or source bound selects the unchanged
`R2.Read.putText` damaged-table error on the initial logical output. Native
I/O completion and failure follow `ErrorDamagedResult`, including failures
while flushing stdout or writing stderr. Completed diagnostic output has
status four, the exact damaged-table message and its newline. The proof
includes completion, safety of every finite prefix and an inhabited native
exit result.

All diagnostic CPU blocks, stdout flushing, stderr writes and exits execute in
the shared Linux and advisory process model. Requested write bounds are derived
from the actual native loop resources. Every finite admitted partial, zero and
errno reply is covered. The escaped source-rejection proof tracks the actual
helper CALL slot overwritten by the three word reads. Its current writability
is derived from those stores and carried through the returned-word dispatch.
Stable diagnostic bytes and the remaining stack words transfer through the
span memory frame.

The addition supplies 63 modules, 134 standard-axiom reports and sixteen loaded-ELF
contracts. The reader gate requires 3,652 library reports and 340 reader ELF
reports. All preceding 324 complete ELF declarations are retained. Initial
text, span and word-helper code derives from checked ELF loads and placements.
The source-bound theorems relate the represented old decoded span to the actual
native words before either rejecting comparison. The raw paths execute the
restored tail transfer, all four slice saves and the real diagnostic CALL.
Their five writable stack slots are derived from the saved words, both decoded
words and the actual incoming span return word. The shared diagnostic entry
has the same native stack depth for Latin and raw source rejection. The loaded
raw contracts also derive initial slice code from the checked ELF text segment.

Mapped representation, readable bytes, writable stack and buffer words,
ownership and separation, fitting fixed diagnostics, bounded pending output,
valid rows for source-bound rejection and finite hardware-admitted replies
remain explicit. Hardware, System V, Linux and machine-model fidelity remain
assumptions. Complete commands, opaque
FFI adequacy, deployed capture, inflate and Darwin remain pending. Captures
remain local, and both C components remain in the TCB.
