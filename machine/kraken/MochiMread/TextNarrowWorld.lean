import MochiMread.TextEscapedSpanWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- Native CPU blocks retain the original Linux output contract and their fixed process state. -/
theorem text_narrow_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine textCpu) stop post fuel cpu) :
    Eventually textNarrowMachine (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world)
      ⟨cpu,world⟩ := by
  induction fuel generalizing cpu with
  | zero =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · simp only [runsWith,reached,↓reduceIte] at completed
  | succ fuel induction =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · have next : (optionalCpuEngine textCpu cpu).All
          (runsWith (optionalCpuEngine textCpu) stop post fuel) := by
        simpa only [runsWith,reached,↓reduceIte] using completed
      apply step_cps
      refine ⟨live,?_⟩
      apply worldWithCpu_step textCpu outputExternal
      exact effects_all_mono _ _ _ (fun current proof => induction current proof) next

theorem text_narrow_machine_witness (state : WorldState ProcessWorld)
    (post : WorldState ProcessWorld → Prop) (step : textNarrowMachine state post) : ∃ final, post final := by
  obtain ⟨live,dispatch⟩ := step
  cases selected : textCpu state.cpu with
  | some effects =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨cpu,result⟩ := effects_all_witness effects _ dispatch
    exact ⟨⟨cpu,state.world⟩,result⟩
  | none =>
    simp only [worldWithCpu,selected] at dispatch
    obtain ⟨opcode,⟨input,current,pending,mode⟩,replies⟩ := dispatch
    obtain ⟨⟨outcome,transition⟩,results⟩ := replies input current pending mode
    exact ⟨completeKernel state.cpu outcome,results outcome transition⟩

theorem text_narrow_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually textNarrowMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := text_narrow_machine_witness initial middle transition
    exact induction next result

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_narrow_cpu_block_world
#print axioms Mochi.Machine.Mread.text_narrow_machine_witness
#print axioms Mochi.Machine.Mread.text_narrow_eventually_witness
