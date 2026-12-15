import MochiMread.AdviceFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Every actual advisory syscall dispatches all admitted successes and errors with its current arguments. -/
theorem advice_step_at (data : MachineData) (pc : Int64) (world : ProcessWorld)
    (post : WorldState ProcessWorld → Prop) (live : world.status=none)
    (opcode : Syscall.fetch data.dmem pc=true) (number : data.regs.rax=28) (advice : data.regs.rdx=4)
    (admission : ∃ input : Input OutputWorld,
      input.state=⟨data,pc⟩ ∧ input.pending=world.output ∧ Admitted input)
    (next : ∀ input : Input OutputWorld, input.state=⟨data,pc⟩ →
      input.pending=world.output → Admitted input →
      ∀ outcome, AdviceOutput input outcome → post (completeKernel ⟨data,pc⟩ outcome)) :
    adviceMachine ⟨⟨data,pc⟩,world⟩ post := by
  refine ⟨live,?_⟩
  have cpu : errorCpu ⟨data,pc⟩=none := by
    simp only [errorCpu,unsupportedFallbackCpu,stringCpu,scalarFallbackCpu,
      kernel_cpu_current_syscall ⟨data,pc⟩ opcode]
  simp only [worldWithCpu,cpu]
  refine ⟨opcode,admission,?_⟩
  intro input current pending mode
  refine ⟨advice_output_available input ?_ ?_,next input current pending mode⟩
  · simpa only [current] using number
  · simpa only [current] using advice

/-- Every existing finite native CPU block lifts into the advisory world with the same live process state. -/
theorem advice_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine errorCpu) stop post fuel cpu) :
    Eventually adviceMachine
      (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world) ⟨cpu,world⟩ :=
  advice_wide_eventually _ _ (wide_error_cpu_block_world stop post fuel cpu world live completed)

/-- Every admitted advisory-world transition has an inhabited successor satisfying its postcondition. -/
theorem advice_machine_witness (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (step : adviceMachine state post) : ∃ final, post final := by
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

/-- Every complete advisory-world execution has an inhabited final result. -/
theorem advice_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually adviceMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := advice_machine_witness initial middle transition
    exact induction next result

end Mochi.Machine.Mread
