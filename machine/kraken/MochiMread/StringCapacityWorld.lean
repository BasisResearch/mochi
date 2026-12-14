import MochiMread.StringMachine

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- The actual capacity guard retains all data and selects insertion or the write loop. -/
theorem put_string_capacity_world (data : MachineData) (base : Int64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) :
    Eventually stringMachine
      (fun final => final.cpu.pc=base+(if data.regs.rdx=65536 then 88 else 48) ∧
        WordFrame data final.cpu.data ∧ final.cpu.data.regs=data.regs ∧ final.world=world)
      ⟨⟨data,base+79⟩,world⟩ := by
  let target := base+(if data.regs.rdx=65536 then 88 else 48)
  let post := fun state : MachineState => WordFrame data state.data ∧ state.data.regs=data.regs
  have completed : runsWith (optionalCpuEngine stringCpu) target post 2 ⟨data,base+79⟩ := by
    apply put_string_capacity_exec (optionalCpuEngine stringCpu) string_scalar_executor data base target
      0 post code (by
        by_cases full : data.regs.rdx=65536
        · simp only [target,full,↓reduceIte]
          exact ⟨relative_pc_ne base 79 88 (by decide) (by decide) (by decide),
            relative_pc_ne base 86 88 (by decide) (by decide) (by decide)⟩
        · simp only [target,full,↓reduceIte]
          exact ⟨relative_pc_ne base 79 48 (by decide) (by decide) (by decide),
            relative_pc_ne base 86 48 (by decide) (by decide) (by decide)⟩)
    intro current memory vectors registers
    simp only [target,runsWith,↓reduceIte]
    exact ⟨⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
      by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩,registers⟩
  have reached := string_cpu_block_world target post 2 ⟨data,base+79⟩ world live completed
  apply eventually_weaken stringMachine _ _ _ ?_ reached
  rintro final ⟨position,⟨frame,registers⟩,sameWorld⟩
  exact ⟨position,frame,registers,sameWorld⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_capacity_world
