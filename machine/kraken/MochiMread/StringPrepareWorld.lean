import MochiMread.StringMachine
import MochiMread.StringPointerWorld
import MochiMread.StringPrepareCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 1024
set_option maxHeartbeats 40000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- The three actual preparation instructions reach the write with exact registers and retained world. -/
theorem put_string_write_prepare_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none) (code : BytesAt data.dmem base.toBitVec putStringBytes) :
    Eventually stringMachine
      (fun final => final.cpu.pc=base+99 ∧ final.cpu.data.dmem=data.dmem ∧
        final.cpu.data.zmms=data.zmms ∧
        final.cpu.data.regs=
          { data.regs with
            rsi := UInt64.ofBitVec (base+2121648).toBitVec
            rax := data.regs.rdi } ∧ final.world=world)
      ⟨⟨data,base+88⟩,world⟩ := by
  have reached := put_string_pointer_world data base world live code
  apply eventually_trans stringMachine _ _ _ reached
  rintro ⟨⟨prepared,pc⟩,preparedWorld⟩ ⟨position,memory,vectors,registers,sameWorld⟩
  change pc=base+95 at position
  subst pc
  change preparedWorld=world at sameWorld
  subst preparedWorld
  dsimp only at memory vectors registers
  have preparedCode : BytesAt prepared.dmem base.toBitVec putStringBytes := by
    rw [memory]
    exact code
  let numberPost := fun state : MachineState =>
    state.data.dmem=prepared.dmem ∧ state.data.zmms=prepared.zmms ∧
      state.data.regs={prepared.regs with rax := prepared.regs.rdi}
  have number := put_string_number_block (optionalCpuEngine stringCpu)
    string_scalar_executor prepared base preparedCode
  have finished := string_cpu_block_world (base+99) numberPost 2 ⟨prepared,base+95⟩ world live number
  apply eventually_weaken stringMachine _ _ _ ?_ finished
  rintro final ⟨atWrite,⟨finalMemory,finalVectors,finalRegs⟩,finalWorld⟩
  refine ⟨atWrite,finalMemory.trans memory,finalVectors.trans vectors,?_,finalWorld⟩
  rw [finalRegs,registers]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_write_prepare_world
