import MochiMread.SpanValues

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The three emitted instructions double the row, set the zero default and compute its byte offset. -/
theorem span_first_offset_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (offset : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : ∀ pc : Nat, pc ∈ [91,94,96] → base+Int64.ofNat pc≠stop)
    (computed : offset=UInt64.ofBitVec
      ((data.regs.rdx.toBitVec+data.regs.rdx.toBitVec)*8#64+16#64))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := data.regs.rdx+data.regs.rdx,
        rax := 0,
        rsi := offset} →
      runsWith execute stop post fuel ⟨current,base+104⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+91⟩ := by
  refine runsWith_reader_scalar_step executor (outside 91 (by decide)) (span_fetch_91 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 94 (by decide)) (span_fetch_94 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 96 (by decide)) (span_fetch_96 _ base code) ?_
  simp_mmap_at
  simp only [reader_line_scaled_address,Reg64s.get64]
  apply resume
  · rfl
  · rfl
  · simp only [computed,UInt64.toBitVec_add]

/-- The actual first-cell guard selects the word call or the zero default. -/
theorem span_first_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+104≠stop ∧ base+107≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.r10.toNat<data.regs.rsi.toNat then 114 else 109)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+104⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (span_fetch_104 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (span_fetch_107 _ base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    apply next <;> rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_first_offset_exec
#print axioms Mochi.Machine.Mread.span_first_guard_exec
