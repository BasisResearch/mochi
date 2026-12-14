import MochiMread.NumberWritePointer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual LEA supplies the native output address through an abstract continuation. -/
theorem put_number_pointer_state_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes) (outside : base+200 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := UInt64.ofBitVec (base+2121488).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+207⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+200⟩ := by
  apply put_number_write_pointer_exec execute executor data base stop fuel post code outside
  exact resume _ rfl rfl rfl

/-- All five emitted setup instructions prepare precisely write(1, buffer, pending). -/
theorem put_number_full_write_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [200,207,212,213,224] → base+Int64.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := UInt64.ofBitVec (base+2121488).toBitVec,rdi := 1,rax := 1} →
      runsWith execute stop post fuel ⟨current,base+227⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+200⟩ := by
  apply put_number_pointer_state_exec execute executor data base stop (fuel+4) post code
    (outside 200 (by decide))
  intro pointer memory vectors registers
  have currentCode : BytesAt pointer.dmem base.toBitVec putNumberBytes := by simpa only [memory] using code
  refine runsWith_reader_scalar_step executor (outside 207 (by decide))
    (put_number_original_fetch_207 pointer.dmem base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 212 (by decide))
    (put_number_original_fetch_212 pointer.dmem base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 213 (by decide))
    (put_number_original_fetch_213 pointer.dmem base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 224 (by decide))
    (put_number_original_fetch_224 pointer.dmem base currentCode) ?_
  simp_mmap_at
  refine resume _ memory vectors ?_
  simp only [registers]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_pointer_state_exec
#print axioms Mochi.Machine.Mread.put_number_full_write_prepare_exec
