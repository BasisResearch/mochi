import MochiMread.StringComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall

/-- Every accepted CPU or Linux output transition has an inhabited successor. -/
theorem string_machine_witness (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (step : stringMachine state post) : ∃ final, post final := by
  change state.world.status=none ∧ worldWithCpu stringCpu outputExternal state post at step
  obtain ⟨live,dispatch⟩ := step
  cases selected : stringCpu state.cpu with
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
theorem string_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually stringMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := string_machine_witness initial middle transition
    exact induction next result

/-- Every finite instruction and kernel prefix of the complete string call is safe. -/
theorem put_string_complete_safe (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (resources : StringResources owned caller base stop) (text : List UInt8)
    (payload : ByteArray) (output : OutputWorld)
    (pending : StringPending owned caller base payload caller)
    (source : BytesAt caller.dmem caller.regs.rdi.toBitVec (text++[0]))
    (sourceOwned : ∀ index, index < (text++[0]).length →
      owned (caller.regs.rdi.toBitVec+BitVec.ofNat 64 index))
    (nonzero : ∀ byte, byte ∈ text → byte ≠ 0) :
    ∀ count, safePrefix stringMachine
      (StringResult owned caller base stop output.stderr (output.stdout.toList++payload.toList++text))
      count ⟨⟨caller,base⟩,⟨output,none⟩⟩ := by
  exact eventually_safe_prefixes
    (put_string_world owned caller base stop resources text payload output pending source sourceOwned nonzero)

/-- The complete native helper has a final output result. -/
theorem put_string_complete_witness (owned : BitVec 64 → Prop) (caller : MachineData) (base stop : Int64)
    (resources : StringResources owned caller base stop) (text : List UInt8)
    (payload : ByteArray) (output : OutputWorld)
    (pending : StringPending owned caller base payload caller)
    (source : BytesAt caller.dmem caller.regs.rdi.toBitVec (text++[0]))
    (sourceOwned : ∀ index, index < (text++[0]).length →
      owned (caller.regs.rdi.toBitVec+BitVec.ofNat 64 index))
    (nonzero : ∀ byte, byte ∈ text → byte ≠ 0) :
    ∃ final, StringResult owned caller base stop output.stderr
      (output.stdout.toList++payload.toList++text) final := by
  exact string_eventually_witness _ _
    (put_string_world owned caller base stop resources text payload output pending source sourceOwned nonzero)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.string_machine_witness
#print axioms Mochi.Machine.Mread.string_eventually_witness
#print axioms Mochi.Machine.Mread.put_string_complete_safe
#print axioms Mochi.Machine.Mread.put_string_complete_witness
