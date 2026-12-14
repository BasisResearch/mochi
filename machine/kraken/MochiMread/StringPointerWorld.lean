import MochiMread.StringMachine
import MochiMread.StringPrepareCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 1024
set_option maxHeartbeats 40000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

theorem put_string_pointer_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none) (code : BytesAt data.dmem base.toBitVec putStringBytes) :
    Eventually stringMachine
      (fun final => final.cpu.pc=base+95 ∧ final.cpu.data.dmem=data.dmem ∧
        final.cpu.data.zmms=data.zmms ∧
        final.cpu.data.regs={data.regs with rsi := UInt64.ofBitVec (base+2121648).toBitVec} ∧
        final.world=world) ⟨⟨data,base+88⟩,world⟩ := by
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
    state.data.regs={data.regs with rsi := UInt64.ofBitVec (base+2121648).toBitVec}
  have completed := put_string_pointer_block (optionalCpuEngine stringCpu)
    string_scalar_executor data base code
  have reached := string_cpu_block_world (base+95) post 1 ⟨data,base+88⟩ world live completed
  apply eventually_weaken stringMachine _ _ _ ?_ reached
  rintro final ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  exact ⟨position,memory,vectors,registers,sameWorld⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_pointer_world
