import MochiMread.NumberBufferInserted

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Loading the saved character preserves the pending buffer, source pointer and caller frame. -/
theorem NumberBufferInput.loaded {owned caller base text payload before after}
    (input : NumberBufferInput owned caller base text payload before) (byte : UInt8)
    (memory : after.dmem=before.dmem) (vectors : after.zmms=before.zmms)
    (registers : after.regs={before.regs with r9 := byte.toUInt64}) :
    NumberBufferInput owned caller base text payload after := by
  have frame : WordFrame before after :=
    ⟨memory,vectors,by simp only [registers],by simp only [registers],by simp only [registers],
      by simp only [registers],by simp only [registers],by simp only [registers],by simp only [registers]⟩
  exact input.readOnly frame (by simp only [registers]) (by simp only [registers]) (by simp only [registers])

/-- Pure guard instructions preserve the complete pending-buffer interpretation. -/
theorem NumberBufferInput.sameRegisters {owned caller base text payload before after}
    (input : NumberBufferInput owned caller base text payload before)
    (memory : after.dmem=before.dmem) (vectors : after.zmms=before.zmms)
    (registers : after.regs=before.regs) : NumberBufferInput owned caller base text payload after := by
  have frame : WordFrame before after :=
    ⟨memory,vectors,by simp only [registers],by simp only [registers],by simp only [registers],
      by simp only [registers],by simp only [registers],by simp only [registers],by simp only [registers]⟩
  exact input.readOnly frame (by simp only [registers]) (by simp only [registers]) (by simp only [registers])

/-- The actual MOVZX loads the current decimal source byte while retaining all loop resources. -/
theorem put_number_loaded_world (owned : BitVec 64 → Prop) (caller data : MachineData) (base : Int64)
    (resources : NumberOutputResources owned caller base) (byte : UInt8) (rest : List UInt8)
    (payload : ByteArray) (world : ProcessWorld) (live : world.status=none)
    (input : NumberBufferInput owned caller base (byte::rest) payload data) :
    Eventually numberMachine
      (fun final => final.cpu.pc=base+159 ∧ final.world=world ∧
        NumberBufferInput owned caller base (byte::rest) payload final.cpu.data ∧
        final.cpu.data.regs.r9.toBitVec.take 8=byte.toBitVec) ⟨⟨data,base+155⟩,world⟩ := by
  let post := fun state : MachineState =>
    NumberBufferInput owned caller base (byte::rest) payload state.data ∧
      state.data.regs.r9.toBitVec.take 8=byte.toBitVec
  have cpu : runsWith (optionalCpuEngine numberCpu) (base+159) post 1 ⟨data,base+155⟩ := by
    apply put_number_source_byte_exec _ number_scalar_executor data base (base+159) byte 0 post
      (resources.currentCode input.toNumberBufferCore)
      (relative_pc_ne base 155 159 (by decide) (by decide) (by decide))
      (number_reverse_head data.dmem data.regs.r8.toBitVec byte rest input.source)
    intro current memory vectors registers
    apply runsWith_stop (optionalCpuEngine numberCpu) (base+159) post 0 ⟨current,base+159⟩ rfl
    refine ⟨input.loaded byte memory vectors registers,?_⟩
    have low (word : BitVec 64) : word.take 8=word.setWidth 8 :=
      (BitVec.setWidth_eq_extractLsb' (by decide)).symm
    simp only [registers,UInt8.toBitVec_toUInt64,low,BitVec.setWidth_setWidth_of_le _ (show 8 ≤ 64 by decide),BitVec.setWidth_eq]
  have completed := number_cpu_block_world (base+159) post 1 ⟨data,base+155⟩ world live cpu
  apply eventually_weaken numberMachine _ _ _ ?_ completed
  rintro final ⟨position,⟨nextInput,character⟩,sameWorld⟩
  exact ⟨position,sameWorld,nextInput,character⟩

/-- The actual capacity guard reaches exactly the full-buffer or direct-insertion path. -/
theorem put_number_capacity_input_world (owned : BitVec 64 → Prop) (caller data : MachineData) (base : Int64)
    (resources : NumberOutputResources owned caller base) (text : List UInt8) (payload : ByteArray)
    (world : ProcessWorld) (live : world.status=none)
    (input : NumberBufferInput owned caller base text payload data) :
    Eventually numberMachine
      (fun final => final.cpu.pc=base+(if data.regs.rdx=65536 then 200 else 168) ∧ final.world=world ∧
        NumberBufferInput owned caller base text payload final.cpu.data ∧ final.cpu.data.regs=data.regs)
      ⟨⟨data,base+159⟩,world⟩ := by
  let target := base+(if data.regs.rdx=65536 then 200 else 168)
  let post := fun state : MachineState =>
    NumberBufferInput owned caller base text payload state.data ∧ state.data.regs=data.regs
  have cpu : runsWith (optionalCpuEngine numberCpu) target post 2 ⟨data,base+159⟩ := by
    apply put_number_capacity_exec _ number_scalar_executor data base target 0 post
      (resources.currentCode input.toNumberBufferCore) (by
        by_cases full : data.regs.rdx=65536
        · simp only [target,full,↓reduceIte]
          exact ⟨relative_pc_ne base 159 200 (by decide) (by decide) (by decide),
            relative_pc_ne base 166 200 (by decide) (by decide) (by decide)⟩
        · simp only [target,full,↓reduceIte]
          exact ⟨relative_pc_ne base 159 168 (by decide) (by decide) (by decide),
            relative_pc_ne base 166 168 (by decide) (by decide) (by decide)⟩)
    intro current memory vectors registers
    exact runsWith_stop _ _ _ _ _ rfl ⟨input.sameRegisters memory vectors registers,registers⟩
  have completed := number_cpu_block_world target post 2 ⟨data,base+159⟩ world live cpu
  apply eventually_weaken numberMachine _ _ _ ?_ completed
  rintro final ⟨position,⟨nextInput,registers⟩,sameWorld⟩
  exact ⟨position,sameWorld,nextInput,registers⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberBufferInput.loaded
#print axioms Mochi.Machine.Mread.NumberBufferInput.sameRegisters
#print axioms Mochi.Machine.Mread.put_number_loaded_world
#print axioms Mochi.Machine.Mread.put_number_capacity_input_world
