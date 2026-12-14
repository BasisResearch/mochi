import MochiMread.NumberComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Every accepted CPU or Linux output transition has an inhabited successor. -/
theorem number_machine_witness (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (step : numberMachine state post) : ∃ final, post final := by
  change state.world.status=none ∧ worldWithCpu numberCpu outputExternal state post at step
  obtain ⟨live,dispatch⟩ := step
  cases selected : numberCpu state.cpu with
  | some effects =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨cpu,result⟩ := effects_all_witness effects _ dispatch
    exact ⟨⟨cpu,state.world⟩,result⟩
  | none =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨opcode,⟨input,current,pending,mode⟩,replies⟩ := dispatch
    obtain ⟨⟨outcome,transition⟩,results⟩ := replies input current pending mode
    exact ⟨completeKernel state.cpu outcome,results outcome transition⟩

/-- Total correctness supplies an inhabited final state in the scalar-extended world. -/
theorem number_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually numberMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := number_machine_witness initial middle transition
    exact induction next result

/-- Every finite CPU and Linux kernel prefix of the complete native decimal call is safe. -/
theorem put_number_complete_safe (callerOwned generationOwned outputOwned : BitVec 64 → Prop)
    (caller : MachineData) (base stop : Int64) (payload : ByteArray) (output : OutputWorld)
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload) :
    ∀ count, safePrefix numberMachine
      (NumberResult callerOwned caller base stop output.stderr
        (output.stdout.toList++payload.toList++(toString caller.regs.rdi.toNat).toUTF8.toList))
      count ⟨⟨caller,base⟩,⟨output,none⟩⟩ := by
  exact eventually_safe_prefixes
    (put_number_world callerOwned generationOwned outputOwned caller base stop payload output resources)

/-- The complete native numeric helper has an inhabited final result for every supported UInt64 input. -/
theorem put_number_complete_witness (callerOwned generationOwned outputOwned : BitVec 64 → Prop)
    (caller : MachineData) (base stop : Int64) (payload : ByteArray) (output : OutputWorld)
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload) :
    ∃ final, NumberResult callerOwned caller base stop output.stderr
      (output.stdout.toList++payload.toList++(toString caller.regs.rdi.toNat).toUTF8.toList) final := by
  exact number_eventually_witness _ _
    (put_number_world callerOwned generationOwned outputOwned caller base stop payload output resources)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_machine_witness
#print axioms Mochi.Machine.Mread.number_eventually_witness
#print axioms Mochi.Machine.Mread.put_number_complete_safe
#print axioms Mochi.Machine.Mread.put_number_complete_witness
