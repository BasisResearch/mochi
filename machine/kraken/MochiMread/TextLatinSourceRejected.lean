import MochiMread.TextLatinDamageResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

/-- A rejected native Latin length executes the real guard, error CALL and complete fixed diagnostic. -/
theorem text_latin_bad_length_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (size : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (resources : TextDamageResources owned data base pending)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (invalid : size.toNat<data.regs.r9.toNat) :
    Eventually textMachine (ErrorDamagedResult initial pending)
      ⟨⟨data,base+62⟩,⟨initial,none⟩⟩ := by
  let damage := base+Int64.ofInt (-2672)
  let post := fun state : MachineState => DamagedInitialResources owned state.data damage pending
  have completed : runsWith (optionalCpuEngine textCpu) damage post 4 ⟨data,base+62⟩ := by
    refine text_latin_bad_length_exec data base damage size 1 post resources.code ?_ sizeWord invalid ?_
    · intro offset listed
      apply text_damage_target_distinct base offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
      omega
    · intro current memory vectors registers
      exact text_damage_call_resources_exec owned data current base pending resources memory
        (by rw [registers])
  have reached := text_cpu_block_world damage post 4 ⟨data,base+62⟩ ⟨initial,none⟩ rfl completed
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,ready,sameWorld⟩
  change pc=damage at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact text_damaged_initial_world owned current damage pending initial ready

/-- A rejected offset follows both native unsigned guards before the same complete diagnostic. -/
theorem text_latin_bad_offset_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (size offset : UInt64) (pending : ByteArray) (initial : OutputWorld)
    (resources : TextDamageResources owned data base pending)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (lengthBound : data.regs.r9.toNat≤size.toNat)
    (invalid : size.toNat-data.regs.r9.toNat<offset.toNat) :
    Eventually textMachine (ErrorDamagedResult initial pending)
      ⟨⟨data,base+62⟩,⟨initial,none⟩⟩ := by
  let damage := base+Int64.ofInt (-2672)
  let post := fun state : MachineState => DamagedInitialResources owned state.data damage pending
  have completed : runsWith (optionalCpuEngine textCpu) damage post 8 ⟨data,base+62⟩ := by
    refine text_latin_bad_offset_exec data base damage size offset 1 post resources.code ?_ sizeWord
      offsetWord lengthBound invalid ?_
    · intro position listed
      apply text_damage_target_distinct base position
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
      omega
    · intro current memory vectors registers
      exact text_damage_call_resources_exec owned data current base pending resources memory
        (by rw [registers])
  have reached := text_cpu_block_world damage post 8 ⟨data,base+62⟩ ⟨initial,none⟩ rfl completed
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,ready,sameWorld⟩
  change pc=damage at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  exact text_damaged_initial_world owned current damage pending initial ready

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_bad_length_world
#print axioms Mochi.Machine.Mread.text_latin_bad_offset_world
