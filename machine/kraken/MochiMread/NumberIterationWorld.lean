import MochiMread.NumberIteration
import MochiMread.RunStop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine numberCpu numberMachine

/-- The complete native digit step retains its selected RAM and exact updated registers. -/
structure NumberDigitStep (owned : BitVec 64 → Prop) (before after : MachineData) : Prop where
  memory : after.dmem=numberDigitMemory before.dmem before.regs.r8.toBitVec
    (before.regs.rdi.toNat%10+48).toUInt8
  vectors : after.zmms=before.zmms
  registers : after.regs=
    { before.regs with
      rax := before.regs.rdi
      rcx := before.regs.rsi
      rsi := before.regs.rsi+1
      rdi := (before.regs.rdi.toNat/10).toUInt64
      rdx := (before.regs.rdi.toNat/10).toUInt64
      r8 := before.regs.r8+1 }
  kept : ∀ address, owned address → after.dmem.get? address=before.dmem.get? address

/-- The sixteen-instruction loop body reaches its real next PC while retaining the external world. -/
theorem put_number_digit_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (world : ProcessWorld) (live : world.status=none) (old : Int)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → address ≠ data.regs.r8.toBitVec)
    (writable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some old)
    (constant : data.regs.r9=14757395258967641293) (counter : data.regs.rsi.toNat < 20) :
    Eventually numberMachine
      (fun final => final.cpu.pc=base+(if data.regs.rdi.toNat < 10 then 131 else 80) ∧
        final.world=world ∧ NumberDigitStep owned data final.cpu.data) ⟨⟨data,base+80⟩,world⟩ := by
  let inserted := fun state : MachineState =>
    state.data.dmem=numberDigitMemory data.dmem data.regs.r8.toBitVec (data.regs.rdi.toNat%10+48).toUInt8 ∧
    state.data.zmms=data.zmms ∧
    state.data.regs=
      { data.regs with
        rax := UInt64.ofNat (data.regs.rdi.toNat%10+48)
        rcx := data.regs.rsi
        rsi := data.regs.rsi+1
        rdx := (data.regs.rdi.toNat/10).toUInt64
        r8 := data.regs.r8+1 }
  have cpu : runsWith (optionalCpuEngine numberCpu) (base+119) inserted 12 ⟨data,base+80⟩ := by
    apply put_number_digit_insert_exec owned data base (base+119) old 0 inserted code codeOwned
      separate writable (by
        intro offset member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        exact relative_pc_ne base offset 119 (by omega) (by decide) (by omega)) constant counter
    intro current memory vectors registers
    exact runsWith_stop _ _ _ _ _ rfl ⟨memory,vectors,registers⟩
  have first := number_cpu_block_world (base+119) inserted 12 ⟨data,base+80⟩ world live cpu
  apply eventually_trans numberMachine _ _ _ first
  rintro ⟨⟨stored,pc⟩,currentWorld⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  dsimp only at position sameWorld memory vectors registers
  subst pc
  subst currentWorld
  have kept : ∀ address, owned address → stored.dmem.get? address=data.dmem.get? address := by
    rw [memory]
    exact number_digit_memory_frame data.dmem data.regs.r8.toBitVec
      (data.regs.rdi.toNat%10+48).toUInt8 owned separate
  have storedCode := bytesAt_frame kept codeOwned code
  let target := base+(if data.regs.rdi.toNat < 10 then 131 else 80)
  let post := fun state : MachineState => NumberDigitStep owned data state.data
  have tail : runsWith (optionalCpuEngine numberCpu) target post 4 ⟨stored,base+119⟩ := by
    apply put_number_digit_tail_exec _ number_scalar_executor stored base target 0 post storedCode (by
      intro offset member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      by_cases small : data.regs.rdi.toNat < 10
      · simp only [target,small,↓reduceIte]
        exact relative_pc_ne base offset 131 (by omega) (by decide) (by omega)
      · simp only [target,small,↓reduceIte]
        exact relative_pc_ne base offset 80 (by omega) (by decide) (by omega))
    intro current finalMemory finalVectors finalRegisters
    have sameValue : stored.regs.rdi=data.regs.rdi := by simp only [registers]
    apply runsWith_stop _ _ _ _ _ (by simp only [target,sameValue])
    refine ⟨finalMemory.trans memory,finalVectors.trans vectors,?_,?_⟩
    · simp only [finalRegisters,registers]
    · intro address member
      rw [finalMemory]
      exact kept address member
  have second := number_cpu_block_world target post 4 ⟨stored,base+119⟩ world live tail
  apply eventually_weaken numberMachine _ _ _ ?_ second
  rintro final ⟨position,completed,sameWorld⟩
  exact ⟨position,sameWorld,completed⟩

/-- The digit loop preserves the System V caller frame and every selected RAM byte. -/
theorem NumberDigitStep.callerFrame {owned : BitVec 64 → Prop} {caller before after : MachineData}
    (step : NumberDigitStep owned before after) (frame : StringFrame owned caller before) :
    StringFrame owned caller after := by
  refine ⟨⟨rfl,step.vectors.trans frame.registers.vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simpa only [step.registers] using frame.registers.stack
  · simpa only [step.registers] using frame.registers.rbx
  · simpa only [step.registers] using frame.registers.rbp
  · simpa only [step.registers] using frame.registers.r12
  · simpa only [step.registers] using frame.registers.r13
  · simpa only [step.registers] using frame.registers.r14
  · simpa only [step.registers] using frame.registers.r15
  · intro address member
    exact (step.kept address member).trans (frame.memory address member)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_digit_world
#print axioms Mochi.Machine.Mread.NumberDigitStep.callerFrame
