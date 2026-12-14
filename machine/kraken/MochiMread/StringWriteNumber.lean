import MochiMread.StringWritePointer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The NOP and actual MOV pass the descriptor into the write-number register. -/
theorem put_string_write_number_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : base+95 ≠ stop ∧ base+96 ≠ stop)
    (resume : runsWith execute stop post fuel
      ⟨{data with regs := {data.regs with rax := data.regs.rdi}},base+99⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+95⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_string_fetch_95 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_string_fetch_96 data.dmem base code) ?_
  simp_mmap_at
  exact resume

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_write_number_exec
