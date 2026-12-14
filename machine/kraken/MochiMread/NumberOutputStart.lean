import MochiMread.NumberAddresses

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The complete concrete register and memory state after the four actual output-entry instructions. -/
structure NumberOutputStarted (before after : MachineData) (base : Int64) (count : UInt64) : Prop where
  memory : after.dmem=before.dmem
  vectors : after.zmms=before.zmms
  registers : after.regs=
    { before.regs with
      rdx := count
      r8 := before.regs.rsp+before.regs.rcx-32
      r10 := before.regs.rsp-33
      rbx := UInt64.ofBitVec (base+2121488).toBitVec }

/-- Every supported pending length fits exactly in its loaded native count register. -/
theorem number_pending_word (payload : ByteArray) (capacity : payload.size ≤ 65536) :
    payload.size.toUInt64.toNat=payload.size := by
  simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- Generation retains the native stack pointer that defines the actual scratch array. -/
theorem NumberGenerated.scratchBase {callerOwned generationOwned outputOwned caller entered data base stop payload digits}
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) digits data) :
    data.regs.rsp.toBitVec-32#64=numberScratch caller := by
  rw [generated.frame.registers.stack]
  simp only [entry.registers,numberScratch,numberSavedSlot,UInt64.toBitVec_sub,
    show (8 : UInt64).toBitVec=8#64 by rfl]

/-- The represented initial count and real generated state execute the actual output-entry block. -/
theorem put_number_output_start_world (callerOwned generationOwned outputOwned : BitVec 64 → Prop)
    (caller entered data : MachineData) (base stop : Int64) (payload : ByteArray) (digits : List UInt8)
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) digits data)
    (world : ProcessWorld) (live : world.status=none) :
    Eventually numberMachine
      (fun final => final.cpu.pc=base+155 ∧ final.world=world ∧
        NumberOutputStarted data final.cpu.data base payload.size.toUInt64) ⟨⟨data,base+131⟩,world⟩ := by
  let post := fun state : MachineState => NumberOutputStarted data state.data base payload.size.toUInt64
  have code : BytesAt data.dmem base.toBitVec putNumberBytes :=
    bytesAt_frame (generated.callerMemory resources entry) resources.codeOwned resources.code
  have count : Mem.loadInt data.dmem (base+2121456).toBitVec 8=some (payload.size.toUInt64.toNat : Int) := by
    rw [number_pending_word payload resources.capacity]
    exact generated.countWord resources entry
  have cpu : runsWith (optionalCpuEngine numberCpu) (base+155) post 4 ⟨data,base+131⟩ := by
    apply put_number_output_setup_exec _ number_scalar_executor data base (base+155) payload.size.toUInt64 0 post code
      (by
        intro offset member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        exact relative_pc_ne base offset 155 (by omega) (by decide) (by omega)) count
    intro current memory vectors registers
    exact runsWith_stop _ _ _ _ _ rfl ⟨memory,vectors,registers⟩
  have completed := number_cpu_block_world (base+155) post 4 ⟨data,base+131⟩ world live cpu
  apply eventually_weaken numberMachine _ _ _ ?_ completed
  rintro final ⟨position,started,sameWorld⟩
  exact ⟨position,sameWorld,started⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_pending_word
#print axioms Mochi.Machine.Mread.NumberGenerated.scratchBase
#print axioms Mochi.Machine.Mread.put_number_output_start_world
