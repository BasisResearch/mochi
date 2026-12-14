import MochiMread.StringWriteSetup
import MochiMread.RunStop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxHeartbeats 20000
attribute [local irreducible] runsWith

/-- Exact pointer preparation with the interpreter kept abstract. -/
theorem put_string_pointer_block (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) :
    runsWith execute (base+95)
      (fun state => state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
        state.data.regs={data.regs with rsi := UInt64.ofBitVec (base+2121648).toBitVec})
      1 ⟨data,base+88⟩ := by
  apply put_string_pointer_state_exec execute executor data base (base+95) 0 _ code
    (relative_pc_ne base 88 95 (by decide) (by decide) (by decide))
  intro current memory vectors registers
  exact runsWith_stop execute _ _ _ _ rfl ⟨memory,vectors,registers⟩

/-- Exact write-number preparation with the interpreter kept abstract. -/
theorem put_string_number_block (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) :
    runsWith execute (base+99)
      (fun state => state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
        state.data.regs={data.regs with rax := data.regs.rdi})
      2 ⟨data,base+95⟩ := by
  apply put_string_write_number_exec execute executor data base (base+99) 0 _ code
    ⟨relative_pc_ne base 95 99 (by decide) (by decide) (by decide),
      relative_pc_ne base 96 99 (by decide) (by decide) (by decide)⟩
  exact runsWith_stop execute _ _ _ _ rfl ⟨rfl,rfl,rfl⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_pointer_block
#print axioms Mochi.Machine.Mread.put_string_number_block
