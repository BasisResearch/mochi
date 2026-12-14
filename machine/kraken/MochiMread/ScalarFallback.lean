import MochiMread.SyscallMachine

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- A scalar decoder handles an explicitly unsupported CPU boundary. -/
def scalarFallbackCpu (fallback : MachineState → Effects) (state : MachineState) : Option Effects :=
  match kernelCpu state with
  | some (.unimplemented _) => some (fallback state)
  | result => result

/-- Every successful original CPU effects tree retains its complete postcondition. -/
theorem scalar_fallback_cpu_refines (fallback : MachineState → Effects)
    (state : MachineState) (post : MachineState → Prop)
    (completed : (optionalCpuEngine kernelCpu state).All post) :
    (optionalCpuEngine (scalarFallbackCpu fallback) state).All post := by
  cases current : kernelCpu state with
  | none => simp only [optionalCpuEngine,current,Effects.All] at completed
  | some effects =>
    cases effects <;> simp_all [optionalCpuEngine,scalarFallbackCpu,Effects.All]

/-- Existing finite CPU blocks retain their instruction bound under scalar extension. -/
theorem scalar_fallback_runs (fallback : MachineState → Effects)
    (stop : Int64) (post : MachineState → Prop) (fuel : Nat) (state : MachineState)
    (completed : runsWith (optionalCpuEngine kernelCpu) stop post fuel state) :
    runsWith (optionalCpuEngine (scalarFallbackCpu fallback)) stop post fuel state := by
  exact runsWith_engine_refinement _ _ (scalar_fallback_cpu_refines fallback)
    stop post fuel state completed

/-- Successful CPU and external transitions retain their exact world postcondition. -/
theorem scalar_fallback_world_refines {World : Type} (fallback : MachineState → Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (state : WorldState World) (post : WorldState World → Prop)
    (completed : worldWithCpu kernelCpu external state post) :
    worldWithCpu (scalarFallbackCpu fallback) external state post := by
  cases current : kernelCpu state.cpu with
  | none => simpa only [worldWithCpu,scalarFallbackCpu,current] using completed
  | some effects =>
    cases effects <;> simp_all [worldWithCpu,scalarFallbackCpu,Effects.All]

/-- The Linux output world retains its process status and kernel contracts. -/
def scalarOutputMachine (fallback : MachineState → Effects)
    (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  state.world.status=none ∧ worldWithCpu (scalarFallbackCpu fallback) outputExternal state post

/-- Every established output transition is valid in the scalar extension. -/
theorem scalar_output_step_refines (fallback : MachineState → Effects)
    (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : outputMachine state post) : scalarOutputMachine fallback state post := by
  exact ⟨completed.1,scalar_fallback_world_refines fallback outputExternal state post completed.2⟩

/-- Whole output-world proofs compose with additional decoded scalar forms. -/
theorem scalar_output_eventually (fallback : MachineState → Effects)
    (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually outputMachine post state) :
    Eventually (scalarOutputMachine fallback) post state := by
  induction completed with
  | done current result => exact .done current result
  | step current mid transition next induction =>
    exact .step current mid (scalar_output_step_refines fallback current mid transition) induction

end Mochi.Machine.Mread.Syscall
#print axioms Mochi.Machine.Mread.Syscall.scalar_fallback_cpu_refines
#print axioms Mochi.Machine.Mread.Syscall.scalar_fallback_runs
#print axioms Mochi.Machine.Mread.Syscall.scalar_fallback_world_refines
#print axioms Mochi.Machine.Mread.Syscall.scalar_output_step_refines
#print axioms Mochi.Machine.Mread.Syscall.scalar_output_eventually
