import MochiMread.SpanCalls

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The four actual header arguments prepare the pointer, offset and native capacity. -/
theorem span_header_args_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (payload capacity : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : ∀ pc : Nat, pc ∈ [40,47,52,56] → base+Int64.ofNat pc≠stop)
    (pointerWord : Mem.loadInt data.dmem (base+2115808).toBitVec 8=some (payload.toNat : Int))
    (computed : capacity=UInt64.ofBitVec (data.regs.rdx.toBitVec >>> 3)-2)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := payload,rsi := 8,rdx := capacity} →
      runsWith execute stop post fuel ⟨current,base+60⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+40⟩ := by
  refine span_global_40_exec execute executor data base stop payload (fuel+3) post code
    (outside 40 (by decide)) pointerWord ?_
  intro pointed memory vectors registers
  have currentCode : BytesAt pointed.dmem base.toBitVec readerSpanBytes := by simpa only [memory] using code
  refine runsWith_reader_scalar_step executor (outside 47 (by decide)) (span_fetch_47 _ base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 52 (by decide)) (span_fetch_52 _ base currentCode) ?_
  simp_mmap_at
  intro shiftAuxiliary shiftOverflow
  refine runsWith_reader_scalar_step executor (outside 56 (by decide)) (span_fetch_56 _ base currentCode) ?_
  simp_mmap_at
  apply resume
  · exact memory
  · exact vectors
  · rw [registers]
    simp only [computed,UInt64.ofBitVec_sub,
      show ((3#64).take 8).toNat &&& 63=3 by decide]

/-- The emitted mask and shift select precisely the escaped row and half-count words. -/
theorem span_row_args_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (row count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : ∀ pc : Nat, pc ∈ [70,80,83] → base+Int64.ofNat pc≠stop)
    (computedRow : row=UInt64.ofBitVec (0x3fffffffffffffff#64 &&& data.regs.rcx.toBitVec))
    (computedCount : count=UInt64.ofBitVec (data.regs.rax.toBitVec >>> 1))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := row,rax := count} →
      runsWith execute stop post fuel ⟨current,base+86⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+70⟩ := by
  refine runsWith_reader_scalar_step executor (outside 70 (by decide)) (span_fetch_70 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 80 (by decide)) (span_fetch_80 _ base code) ?_
  simp_mmap_at
  intro shiftAuxiliary
  refine runsWith_reader_scalar_step executor (outside 83 (by decide)) (span_fetch_83 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  apply resume
  · rfl
  · rfl
  · rw [computedRow,computedCount]
    simp only [show ((1#64).take 8).toNat &&& 63=1 by decide,
      UInt64.ofBitVec_and,UInt64.ofBitVec_toBitVec,
      show UInt64.ofBitVec 0x3fffffffffffffff#64=(4611686018427387903 : UInt64) by rfl]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_header_args_exec
#print axioms Mochi.Machine.Mread.span_row_args_exec
