import MochiMread.NumberByte

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual sentinel equals the live source pointer exactly when its represented suffix is empty. -/
theorem NumberBufferCore.empty_iff {owned caller base text data}
    (input : NumberBufferCore owned caller base text data) : data.regs.r8=data.regs.r10 ↔ text=[] := by
  constructor
  · intro equal
    have bits := congrArg UInt64.toBitVec equal
    rw [input.position] at bits
    have zero : BitVec.ofNat 64 text.length=0#64 :=
      (BitVec.add_right_inj data.regs.r10.toBitVec).mp (by simpa only [BitVec.add_zero] using bits)
    have length := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat,show (0#64).toNat=0 by rfl] at length
    have bounded := input.bounded
    have empty : text.length=0 := by omega
    exact List.length_eq_zero_iff.mp empty
  · intro empty
    apply UInt64.toBitVec_inj.mp
    simpa only [empty,List.length_nil,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using input.position

/-- The actual source-tail comparison retains the complete buffer interpretation at its selected PC. -/
theorem put_number_buffer_tail_world (owned : BitVec 64 → Prop) (caller data : MachineData) (base : Int64)
    (resources : NumberOutputResources owned caller base) (text : List UInt8) (payload : ByteArray)
    (world : ProcessWorld) (live : world.status=none)
    (input : NumberBufferInput owned caller base text payload data) :
    Eventually numberMachine
      (fun final => final.cpu.pc=base+(if text=[] then 195 else 155) ∧ final.world=world ∧
        NumberBufferInput owned caller base text payload final.cpu.data) ⟨⟨data,base+190⟩,world⟩ := by
  let target := base+(if text=[] then 195 else 155)
  let post := fun state : MachineState => NumberBufferInput owned caller base text payload state.data
  have cpu : runsWith (optionalCpuEngine numberCpu) target post 2 ⟨data,base+190⟩ := by
    apply put_number_output_tail_exec _ number_scalar_executor data base target 0 post
      (resources.currentCode input.toNumberBufferCore) (by
        by_cases empty : text=[]
        · simp only [target,empty,↓reduceIte]
          exact ⟨relative_pc_ne base 190 195 (by decide) (by decide) (by decide),
            relative_pc_ne base 193 195 (by decide) (by decide) (by decide)⟩
        · simp only [target,empty,↓reduceIte]
          exact ⟨relative_pc_ne base 190 155 (by decide) (by decide) (by decide),
            relative_pc_ne base 193 155 (by decide) (by decide) (by decide)⟩)
    intro current memory vectors registers
    simp only [input.toNumberBufferCore.empty_iff]
    exact runsWith_stop _ _ _ _ _ rfl (input.sameRegisters memory vectors registers)
  have completed := number_cpu_block_world target post 2 ⟨data,base+190⟩ world live cpu
  apply eventually_weaken numberMachine _ _ _ ?_ completed
  rintro final ⟨position,nextInput,sameWorld⟩
  exact ⟨position,sameWorld,nextInput⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberBufferCore.empty_iff
#print axioms Mochi.Machine.Mread.put_number_buffer_tail_world
