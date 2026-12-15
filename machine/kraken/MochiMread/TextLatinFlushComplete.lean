import MochiMread.TextLatinFlushLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The original inline flush handles every positive pending size, partial write and failure reply. -/
theorem text_latin_flush_complete_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : TextLatinFlushResources caller base payload)
    (positive : 0<payload.size) (count : caller.regs.rdx.toNat=payload.size)
    (descriptor : caller.regs.rdi=1) :
    Eventually textMachine (TextLatinFlushResult caller base initial payload)
      ⟨⟨caller,base+320⟩,⟨initial,none⟩⟩ := by
  let preparedPost := fun state : MachineState => state.data.dmem=caller.dmem ∧
    state.data.zmms=caller.zmms ∧
    state.data.regs={caller.regs with rsi := UInt64.ofBitVec (base+2118240).toBitVec,rax := caller.regs.rdi}
  have prepared : runsWith (optionalCpuEngine textCpu) (base+339) preparedPost 3 ⟨caller,base+320⟩ := by
    apply text_latin_flush_prepare_exec caller base (base+339) 0 preparedPost resources.code
      ⟨relative_pc_ne base 320 339 (by decide) (by decide) (by decide),
       relative_pc_ne base 327 339 (by decide) (by decide) (by decide),
       relative_pc_ne base 336 339 (by decide) (by decide) (by decide)⟩
    intro current memory vectors registers
    exact runsWith_stop _ _ _ _ _ rfl ⟨memory,vectors,registers⟩
  have reached := text_cpu_block_world (base+339) preparedPost 3 ⟨caller,base+320⟩
    ⟨initial,none⟩ rfl prepared
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change pc=base+339 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  change current.dmem=caller.dmem at memory
  change current.zmms=caller.zmms at vectors
  change current.regs={caller.regs with
    rsi := UInt64.ofBitVec (base+2118240).toBitVec,rax := caller.regs.rdi} at registers
  apply text_latin_flush_loop_world caller initial payload base resources payload.size 0
    ⟨⟨current,base+339⟩,⟨initial,none⟩⟩ positive
  refine ⟨rfl,⟨memory,vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,by omega,rfl,?_,rfl⟩
  · simp only [registers]
  · simp only [registers]
  · simp only [registers]
  · simp only [registers]
  · simp only [registers]
  · simp only [registers]
  · simp only [registers]
  · simpa only [registers] using descriptor
  · simpa only [registers] using descriptor
  · simpa only [registers] using count
  · simp only [registers,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero]
  · simp only [registers]
  · simp only [registers]
  · simp only [registers]
  · simp only [List.take_zero,List.append_nil]

theorem text_latin_flush_complete_safe (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : TextLatinFlushResources caller base payload)
    (positive : 0<payload.size) (count : caller.regs.rdx.toNat=payload.size)
    (descriptor : caller.regs.rdi=1) :
    ∀ steps, safePrefix textMachine (TextLatinFlushResult caller base initial payload)
      steps ⟨⟨caller,base+320⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_flush_complete_world caller initial payload base resources positive count descriptor)

theorem text_latin_flush_complete_witness (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : TextLatinFlushResources caller base payload)
    (positive : 0<payload.size) (count : caller.regs.rdx.toNat=payload.size)
    (descriptor : caller.regs.rdi=1) :
    ∃ final : WorldState ProcessWorld, TextLatinFlushResult caller base initial payload final :=
  text_eventually_witness _ _
    (text_latin_flush_complete_world caller initial payload base resources positive count descriptor)

end Mochi.Machine.Mread
