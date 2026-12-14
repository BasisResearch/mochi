import MochiMread.StringWriteNumber

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 30000
attribute [local irreducible] runsWith

/-- The actual LEA passes its computed pointer and the unchanged frame to a continuation. -/
theorem put_string_pointer_state_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) (outside : base+88 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := UInt64.ofBitVec (base+2121648).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+95⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+88⟩ := by
  apply put_string_write_pointer_exec execute executor data base stop fuel post code outside
  exact resume _ rfl rfl rfl

/-- The actual pointer, NOP and write-number instructions preserve the CPU frame. -/
theorem put_string_full_write_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [88,95,96] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rsi := UInt64.ofBitVec (base+2121648).toBitVec
        rax := data.regs.rdi} →
      runsWith execute stop post fuel ⟨current,base+99⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+88⟩ := by
  apply put_string_pointer_state_exec execute executor data base stop (fuel+2) post code
    (outside 88 (by decide))
  intro pointer pointerMemory pointerVectors pointerRegisters
  have pointerCode : BytesAt pointer.dmem base.toBitVec putStringBytes := by
    simpa only [pointerMemory] using code
  apply put_string_write_number_exec execute executor pointer base stop fuel post pointerCode
    ⟨outside 95 (by decide),outside 96 (by decide)⟩
  apply resume
  · exact pointerMemory
  · exact pointerVectors
  · simp only [pointerRegisters]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_pointer_state_exec
#print axioms Mochi.Machine.Mread.put_string_full_write_prepare_exec
