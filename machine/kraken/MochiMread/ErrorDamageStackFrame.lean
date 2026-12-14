import MochiMread.ErrorArgumentFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- A table helper's selected byte relation carries the complete original-RAM diagnostic resources. -/
theorem DamagedInitialResources.stackFrame (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (payload : ByteArray) (inputs : DamagedInitialResources owned data base payload)
    (frame : ∀ p, DamagedInitialRead owned data base p → current.dmem.get? p=data.dmem.get? p)
    (stack : current.regs.rsp=data.regs.rsp) :
    DamagedInitialResources owned current base payload := by
  let projected : MachineData := {data with regs := (damagedDie3Data data base).regs}
  let after : MachineData := {current with regs := (damagedDie3Data current base).regs}
  have code : BytesAt current.dmem base.toBitVec readerDamagedBytes :=
    bytesAt_frame frame (fun i bounded => Or.inr (Or.inl ⟨i,bounded,rfl⟩)) inputs.code
  have helper : BytesAt current.dmem (base+Int64.ofInt (-16)).toBitVec readerDieBytes :=
    bytesAt_frame frame (fun i bounded => Or.inl (inputs.helperOwned i bounded)) inputs.helper
  have handlerFrame : ∀ p, ErrorInitialRead owned projected (base+Int64.ofInt (-176)) p →
      after.dmem.get? p=projected.dmem.get? p :=
    fun p member => frame p (Or.inr (Or.inr (Or.inr member)))
  have handlerStack : after.regs.rsp=projected.regs.rsp := by
    simp only [after,projected,damaged_die3_arguments,stack]
  have handlerArgument : after.regs.rdi=projected.regs.rdi := by
    simp only [after,projected,damaged_die3_arguments]
  have handlerSecond : after.regs.rsi=projected.regs.rsi := by
    simp only [after,projected,damaged_die3_arguments]
  have handlerThird : after.regs.rdx=projected.regs.rdx := by
    simp only [after,projected,damaged_die3_arguments]
  have handler := ErrorInitialFixedInputs.argumentFrame owned projected after (base+Int64.ofInt (-176))
    payload errorDiagnosticBytes inputs.handler handlerFrame handlerStack handlerArgument handlerSecond handlerThird
  refine ⟨code,helper,inputs.helperOwned,?_,handler,?_⟩
  · intro offset member
    obtain ⟨old,slot⟩ := inputs.slots offset member
    refine ⟨old,?_⟩
    rw [stack,damaged_initial_stack_frame owned data current base offset member frame]
    exact slot
  · simpa only [ErrorInitialRead,ErrorBufferOwned,damaged_die3_arguments,stack] using inputs.separate

end Mochi.Machine.Mread
