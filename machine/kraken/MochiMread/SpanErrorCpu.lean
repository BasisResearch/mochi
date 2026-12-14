import MochiMread.ErrorCountCompleteWorld
import MochiMread.SpanSafety

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Decode the established register-only bit reset at an otherwise unsupported boundary. -/
def spanErrorFallback (state : MachineState) : Effects :=
  if spanResetFetch state.data.dmem state.pc then spanBitResetInstruction state
  else .unimplemented "unsupported span bit-reset bytes"

/-- The diagnostic engine extended by the established conservative BTR interpretation. -/
def spanErrorCpu : MachineState → Option Effects :=
  unsupportedFallbackCpu errorCpu spanErrorFallback

/-- The same live process and Linux contracts with the additional native bit reset. -/
def spanErrorMachine (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  state.world.status=none ∧ worldWithCpu spanErrorCpu outputExternal state post

/-- Existing scalar and divide blocks retain their exact instruction effects. -/
theorem span_error_scalar_executor : ReaderScalarExecutor (optionalCpuEngine spanErrorCpu) := by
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
    simp only [spanErrorCpu,unsupportedFallbackCpu,original,optionalCpuEngine,stepWith,fetched]
    rcases decoded with ⟨size,kind⟩
    cases kind <;> rfl
  · intro data pc decoded scalar division
    have prior : stringCpu ⟨data,pc⟩=some (divide64Instruction decoded ⟨data,pc⟩) := by
      simp only [stringCpu,scalarFallbackCpu,kernelCpu,scalar,division,stepReader,divide64Instruction]
    have original : errorCpu ⟨data,pc⟩=some (divide64Instruction decoded ⟨data,pc⟩) := by
      simp only [errorCpu,unsupportedFallbackCpu,prior,divide64Instruction]
    simp only [spanErrorCpu,unsupportedFallbackCpu,original,optionalCpuEngine,divide64Instruction]

/-- Every established diagnostic or Linux transition retains its complete postcondition. -/
theorem span_error_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : errorMachine state post) : spanErrorMachine state post :=
  ⟨completed.1,unsupported_world_refines errorCpu spanErrorFallback outputExternal state post completed.2⟩

/-- The complete native diagnostics and mapped count proofs compose with the bit-reset extension. -/
theorem span_error_eventually (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually errorMachine post state) : Eventually spanErrorMachine post state := by
  induction completed with
  | done current result => exact .done current result
  | step current mid transition next induction =>
    exact .step current mid (span_error_step current mid transition) induction

/-- Finite native CPU blocks retain the live world in the extended engine. -/
theorem span_error_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine spanErrorCpu) stop post fuel cpu) :
    Eventually spanErrorMachine (fun final => final.cpu.pc=stop ∧ post final.cpu ∧ final.world=world)
      ⟨cpu,world⟩ := by
  induction fuel generalizing cpu with
  | zero =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · simp only [runsWith,reached,↓reduceIte] at completed
  | succ fuel induction =>
    by_cases reached : cpu.pc=stop
    · exact .done _ ⟨reached,by simpa only [runsWith,reached,↓reduceIte] using completed,rfl⟩
    · have next : (optionalCpuEngine spanErrorCpu cpu).All
          (runsWith (optionalCpuEngine spanErrorCpu) stop post fuel) := by
        simpa only [runsWith,reached,↓reduceIte] using completed
      apply step_cps
      refine ⟨live,?_⟩
      apply worldWithCpu_step spanErrorCpu outputExternal
      exact effects_all_mono _ _ _ (fun current proof => induction current proof) next

end Mochi.Machine.Mread
