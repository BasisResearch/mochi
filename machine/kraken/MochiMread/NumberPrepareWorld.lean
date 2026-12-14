import MochiMread.NumberWritePrepare

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The five real setup instructions reach write with exact registers and an unchanged external world. -/
theorem put_number_write_prepare_world (data : MachineData) (base : Int64) (world : ProcessWorld)
    (live : world.status=none) (code : BytesAt data.dmem base.toBitVec putNumberBytes) :
    Eventually numberMachine
      (fun final => final.cpu.pc=base+227 ∧ final.cpu.data.dmem=data.dmem ∧
        final.cpu.data.zmms=data.zmms ∧
        final.cpu.data.regs=
          {data.regs with rsi := UInt64.ofBitVec (base+2121488).toBitVec,rdi := 1,rax := 1} ∧
        final.world=world) ⟨⟨data,base+200⟩,world⟩ := by
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧ state.data.zmms=data.zmms ∧
    state.data.regs={data.regs with rsi := UInt64.ofBitVec (base+2121488).toBitVec,rdi := 1,rax := 1}
  have cpu : runsWith (optionalCpuEngine numberCpu) (base+227) post 5 ⟨data,base+200⟩ := by
    apply put_number_full_write_prepare_exec _ number_scalar_executor data base (base+227) 0 post code (by
      intro offset member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      exact relative_pc_ne base offset 227 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    exact runsWith_stop _ _ _ _ _ rfl ⟨memory,vectors,registers⟩
  have completed := number_cpu_block_world (base+227) post 5 ⟨data,base+200⟩ world live cpu
  apply eventually_weaken numberMachine _ _ _ ?_ completed
  rintro final ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  exact ⟨position,memory,vectors,registers,sameWorld⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_write_prepare_world
