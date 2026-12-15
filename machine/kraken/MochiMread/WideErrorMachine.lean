import MochiMread.WideOutputSyscall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The proved extended reader CPU with the larger-request Linux output relation. -/
def wideErrorMachine (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  state.world.status=none ∧ worldWithCpu errorCpu wideOutputExternal state post

/-- Every accepted larger-request output step retains its postcondition in the extended reader CPU. -/
theorem wide_error_output_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : wideOutputMachine state post) : wideErrorMachine state post := by
  refine ⟨completed.1,?_⟩
  apply unsupported_world_refines stringCpu _ wideOutputExternal state post
  change worldWithCpu (unsupportedFallbackCpu kernelCpu (stepWith (fetchWith decodeStringScalar)))
    wideOutputExternal state post
  exact unsupported_world_refines kernelCpu _ wideOutputExternal state post completed.2

theorem wide_error_output_eventually (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually wideOutputMachine post state) : Eventually wideErrorMachine post state := by
  induction completed with
  | done current result => exact .done current result
  | step current mid transition next induction =>
    exact .step current mid (wide_error_output_step current mid transition) induction

/-- Finite CPU blocks preserve the live process world while using the extended engine. -/
theorem wide_error_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine errorCpu) stop post fuel cpu) :
    Eventually wideErrorMachine
      (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ := by
  induction fuel generalizing cpu with
  | zero =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · simp only [runsWith,reached,↓reduceIte] at completed
  | succ fuel induction =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · have next : (optionalCpuEngine errorCpu cpu).All
          (runsWith (optionalCpuEngine errorCpu) stop post fuel) := by
        simpa only [runsWith,reached,↓reduceIte] using completed
      apply step_cps
      refine ⟨live,?_⟩
      apply worldWithCpu_step errorCpu wideOutputExternal
      exact effects_all_mono _ _ _ (fun current proof => induction current proof) next

/-- Every admitted CPU or Linux transition supplies an inhabited successor. -/
theorem wide_error_machine_witness (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (step : wideErrorMachine state post) : ∃ final, post final := by
  obtain ⟨live,dispatch⟩ := step
  cases selected : errorCpu state.cpu with
  | some effects =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨cpu,result⟩ := effects_all_witness effects _ dispatch
    exact ⟨⟨cpu,state.world⟩,result⟩
  | none =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨opcode,⟨input,current,pending,mode⟩,replies⟩ := dispatch
    obtain ⟨⟨outcome,transition⟩,results⟩ := replies input current pending mode
    exact ⟨completeKernel state.cpu outcome,results outcome transition⟩

theorem wide_error_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually wideErrorMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := wide_error_machine_witness initial middle transition
    exact induction next result

end Mochi.Machine.Mread
