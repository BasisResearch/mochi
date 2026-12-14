import MochiMread.ErrorWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

theorem error_scalar_executor : ReaderScalarExecutor (optionalCpuEngine errorCpu) := by
  refine ⟨?_,?_⟩
  · intro data pc decoded fetched
    have original : stringCpu ⟨data,pc⟩=some (instruction decoded ⟨data,pc⟩) := by
      simp only [stringCpu,scalarFallbackCpu,kernelCpu,fetched,stepReader]
      rcases decoded with ⟨size,kind⟩
      cases kind <;> rfl
    simp only [errorCpu,optionalCpuEngine,unsupportedFallbackCpu,original,stepWith,fetched]
    rcases decoded with ⟨size,kind⟩
    cases kind <;> rfl
  · intro data pc decoded scalar division
    have original : stringCpu ⟨data,pc⟩=some (divide64Instruction decoded ⟨data,pc⟩) := by
      simp only [stringCpu,scalarFallbackCpu,kernelCpu,scalar,division,stepReader,divide64Instruction]
    simp only [errorCpu,optionalCpuEngine,unsupportedFallbackCpu,original,divide64Instruction]

/-- Finite CPU blocks preserve the live process world while using the extended engine. -/
theorem error_cpu_block_world (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : ProcessWorld) (live : world.status=none)
    (completed : runsWith (optionalCpuEngine errorCpu) stop post fuel cpu) :
    Eventually errorMachine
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
      apply worldWithCpu_step errorCpu outputExternal
      exact effects_all_mono _ _ _ (fun current proof => induction current proof) next

end Mochi.Machine.Mread
