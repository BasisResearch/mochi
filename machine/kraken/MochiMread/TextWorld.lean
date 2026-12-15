import MochiMread.TextExtraCpu
import MochiMread.AdviceStep

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

theorem text_scalar_executor : ReaderScalarExecutor (optionalCpuEngine textCpu) := by
  refine ⟨?_,?_⟩
  · intro data pc decoded fetched
    have prior : stringCpu ⟨data,pc⟩=some (instruction decoded ⟨data,pc⟩) := by
      simp only [stringCpu,scalarFallbackCpu,kernelCpu,fetched,stepReader]
      rcases decoded with ⟨size,kind⟩
      cases kind <;> rfl
    have original : errorCpu ⟨data,pc⟩=some (instruction decoded ⟨data,pc⟩) := by
      simp only [errorCpu,unsupportedFallbackCpu,prior]
      rcases decoded with ⟨size,kind⟩
      cases kind <;> rfl
    simp only [textCpu,spanErrorCpu,unsupportedFallbackCpu,original,optionalCpuEngine,stepWith,fetched]
    rcases decoded with ⟨size,kind⟩
    cases kind <;> rfl
  · intro data pc decoded scalar division
    have prior : stringCpu ⟨data,pc⟩=some (divide64Instruction decoded ⟨data,pc⟩) := by
      simp only [stringCpu,scalarFallbackCpu,kernelCpu,scalar,division,stepReader,divide64Instruction]
    have original : errorCpu ⟨data,pc⟩=some (divide64Instruction decoded ⟨data,pc⟩) := by
      simp only [errorCpu,unsupportedFallbackCpu,prior,divide64Instruction]
    simp only [textCpu,spanErrorCpu,unsupportedFallbackCpu,original,optionalCpuEngine,divide64Instruction]

theorem text_error_cpu_runs (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (state : MachineState)
    (completed : runsWith (optionalCpuEngine errorCpu) stop post fuel state) :
    runsWith (optionalCpuEngine textCpu) stop post fuel state :=
  text_span_cpu_runs stop post fuel state
    (unsupported_runs errorCpu spanErrorFallback stop post fuel state completed)

theorem text_machine_witness (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (step : textMachine state post) : ∃ final, post final := by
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

/-- Every complete advisory-world execution has an inhabited final result. -/
theorem text_eventually_witness (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually textMachine post state) : ∃ final, post final := by
  induction completed with
  | done initial result => exact ⟨initial,result⟩
  | step initial middle transition continuation induction =>
    obtain ⟨next,result⟩ := text_machine_witness initial middle transition
    exact induction next result

end Mochi.Machine.Mread
