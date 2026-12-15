import MochiMread.WideLinuxOutput

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A current SYSCALL has an inhabited admitted entry and kernel outcome.
Every admitted full-flags/configuration realization must establish the postcondition. -/
def wideOutputExternal (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  fetch state.cpu.data.dmem state.cpu.pc=true ∧
  (∃ input : Input OutputWorld,
    input.state=state.cpu ∧ input.pending=state.world.output ∧ Admitted input) ∧
  ∀ input : Input OutputWorld, input.state=state.cpu → input.pending=state.world.output → Admitted input →
    (∃ outcome, WideLinuxOutput input outcome) ∧
    ∀ outcome, WideLinuxOutput input outcome → post (completeKernel state.cpu outcome)

/-- CPU effects and the explicit kernel interface share the existing world dispatcher. -/
def wideOutputMachine (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  state.world.status=none ∧ worldWithCpu kernelCpu wideOutputExternal state post

/-- Existing finite CPU blocks lift while retaining their fixed live output state. -/
theorem runsWith_wide_output_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine kernelCpu) stop post fuel cpu) :
    Eventually wideOutputMachine
      (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ := by
  induction fuel generalizing cpu with
  | zero =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · simp only [runsWith,reached,↓reduceIte] at completed
  | succ fuel induction =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · have next : (optionalCpuEngine kernelCpu cpu).All
          (runsWith (optionalCpuEngine kernelCpu) stop post fuel) := by
        simpa only [runsWith,reached,↓reduceIte] using completed
      apply step_cps
      refine ⟨live,?_⟩
      apply worldWithCpu_step kernelCpu wideOutputExternal
      exact effects_all_mono _ _ _ (fun current proof => induction current proof) next

/-- Every accepted output-world transition has an inhabited successor postcondition. -/
theorem wide_output_machine_witness (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (step : wideOutputMachine state post) : ∃ final, post final := by
  obtain ⟨live,dispatch⟩ := step
  cases selected : kernelCpu state.cpu with
  | some effects =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨cpu,result⟩ := effects_all_witness effects _ dispatch
    exact ⟨⟨cpu,state.world⟩,result⟩
  | none =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨opcode,⟨input,current,pending,mode⟩,replies⟩ := dispatch
    obtain ⟨⟨outcome,transition⟩,results⟩ := replies input current pending mode
    exact ⟨completeKernel state.cpu outcome,results outcome transition⟩

/-- A completed output-world proof supplies a real final-state witness. -/
theorem wide_output_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually wideOutputMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := wide_output_machine_witness initial middle transition
    exact induction next result

end Mochi.Machine.Mread.Syscall
