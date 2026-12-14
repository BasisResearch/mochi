import MochiMread.NumberDigitRepresentation

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual 32-bit moves and additions retain the old digit index and construct its ASCII value. -/
theorem put_number_digit_values_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [107,109,112] → base+Int64.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rcx := UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 data.regs.rsi.toBitVec))
          rsi := UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 data.regs.rsi.toBitVec+1#32))
          rax := UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 data.regs.rax.toBitVec+48#32)) } →
      runsWith execute stop post fuel ⟨current,base+115⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+107⟩ := by
  refine runsWith_reader_scalar_step executor (outside 107 (by decide))
    (put_number_original_fetch_107 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 109 (by decide))
    (put_number_original_fetch_109 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 112 (by decide))
    (put_number_original_fetch_112 data.dmem base code) ?_
  simp_mmap_at
  refine resume _ rfl rfl ?_
  have low (word : BitVec 64) : word.take 32=BitVec.setWidth 32 word :=
    (BitVec.setWidth_eq_extractLsb' (by decide)).symm
  simp only [low,BitVec.add_comm]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_digit_values_exec
