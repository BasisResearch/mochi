import MochiMread.ErrorEntry
import MochiMread.StringMachine

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Extend exactly the unsupported outer CPU result and retain every other result. -/
def unsupportedFallbackCpu (cpu : MachineState → Option Effects)
    (fallback : MachineState → Effects) (state : MachineState) : Option Effects :=
  match cpu state with
  | some (.unimplemented _) => some (fallback state)
  | result => result

/-- The parameterized extension agrees with the established kernel extension. -/
theorem unsupported_kernel_eq (fallback : MachineState → Effects) :
    unsupportedFallbackCpu kernelCpu fallback=scalarFallbackCpu fallback := rfl

/-- Every previously admitted effects tree retains its entire postcondition. -/
theorem unsupported_cpu_refines (cpu : MachineState → Option Effects)
    (fallback : MachineState → Effects) (state : MachineState) (post : MachineState → Prop)
    (completed : (optionalCpuEngine cpu state).All post) :
    (optionalCpuEngine (unsupportedFallbackCpu cpu fallback) state).All post := by
  cases current : cpu state with
  | none => simp only [optionalCpuEngine,current,Effects.All] at completed
  | some effects =>
    cases effects <;> simp_all [optionalCpuEngine,unsupportedFallbackCpu,Effects.All]

/-- CPU refinements retain the declared stop, postcondition and step bound. -/
theorem unsupported_runs (cpu : MachineState → Option Effects)
    (fallback : MachineState → Effects) (stop : Int64) (post : MachineState → Prop)
    (fuel : Nat) (state : MachineState)
    (completed : runsWith (optionalCpuEngine cpu) stop post fuel state) :
    runsWith (optionalCpuEngine (unsupportedFallbackCpu cpu fallback)) stop post fuel state := by
  exact runsWith_engine_refinement _ _ (unsupported_cpu_refines cpu fallback)
    stop post fuel state completed

/-- All original external boundaries and successful CPU effects retain the world result. -/
theorem unsupported_world_refines {World : Type} (cpu : MachineState → Option Effects)
    (fallback : MachineState → Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (state : WorldState World) (post : WorldState World → Prop)
    (completed : worldWithCpu cpu external state post) :
    worldWithCpu (unsupportedFallbackCpu cpu fallback) external state post := by
  cases current : cpu state.cpu with
  | none => simpa only [worldWithCpu,unsupportedFallbackCpu,current] using completed
  | some effects =>
    cases effects <;> simp_all [worldWithCpu,unsupportedFallbackCpu,Effects.All]

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall

/-- The error helper extends the checked whole-string CPU engine. -/
def errorCpu : MachineState → Option Effects :=
  unsupportedFallbackCpu stringCpu (stepWith (fetchWith decodeErrorScalar))

def errorMachine (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop) : Prop :=
  state.world.status=none ∧ worldWithCpu errorCpu outputExternal state post

theorem error_string_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : stringMachine state post) : errorMachine state post := by
  exact ⟨completed.1,unsupported_world_refines stringCpu _ outputExternal state post completed.2⟩

theorem error_string_eventually (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually stringMachine post state) : Eventually errorMachine post state := by
  induction completed with
  | done current result => exact .done current result
  | step current mid transition next induction =>
    exact .step current mid (error_string_step current mid transition) induction

theorem error_output_step (state : WorldState ProcessWorld) (post : WorldState ProcessWorld → Prop)
    (completed : outputMachine state post) : errorMachine state post :=
  error_string_step state post (string_output_step state post completed)

theorem error_output_eventually (post : WorldState ProcessWorld → Prop) (state : WorldState ProcessWorld)
    (completed : Eventually outputMachine post state) : Eventually errorMachine post state :=
  error_string_eventually post state (scalar_output_eventually _ post state completed)

end Mochi.Machine.Mread
