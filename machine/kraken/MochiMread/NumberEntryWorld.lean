import MochiMread.NumberNativeResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Initial native resources execute all ten real entry instructions with their exact saved-word memory image. -/
theorem put_number_entry_world (callerOwned generationOwned outputOwned : BitVec 64 → Prop)
    (caller : MachineData) (base stop : Int64) (payload : ByteArray)
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (world : ProcessWorld) (live : world.status=none) :
    Eventually numberMachine
      (fun final => final.cpu.pc=base+80 ∧ final.world=world ∧ NumberEntered caller final.cpu.data)
      ⟨⟨caller,base⟩,world⟩ := by
  obtain ⟨old,savedMapped⟩ := resources.savedMapped
  let post := fun state : MachineState => NumberEntered caller state.data
  have cpu : runsWith (optionalCpuEngine numberCpu) (base+80) post 10 ⟨caller,base⟩ := by
    apply put_number_entry_exec callerOwned caller base (base+80) old 0 post resources.code
      resources.codeOwned resources.protectedSaveDisjoint savedMapped (by
        intro offset member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        exact relative_pc_ne base offset 80 (by omega) (by decide) (by omega))
    intro current memory vectors registers
    exact runsWith_stop _ _ _ _ _ rfl ⟨memory,vectors,registers⟩
  have completed := number_cpu_block_world (base+80) post 10 ⟨caller,base⟩ world live cpu
  apply eventually_weaken numberMachine _ _ _ ?_ completed
  rintro final ⟨position,entered,sameWorld⟩
  exact ⟨position,sameWorld,entered⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_entry_world
