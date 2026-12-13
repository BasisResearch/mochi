import MochiMmap.Executor
import Kraken.OmniSemantics

namespace Mochi.Machine.Mmap

/-- The CPU and external operating-system state for a single calling thread. -/
structure WorldState (World : Type) where
  cpu : MachineState
  world : World

/-- An ordinary instruction retains the external state and its original effects. -/
def cpuWorldTransition {World : Type} (execute : MachineState → Effects)
    (s : WorldState World) (post : WorldState World → Prop) : Prop :=
  (execute s.cpu).All (fun cpu => post ⟨cpu,s.world⟩)

theorem cpuWorldTransition_cpu {World : Type} (execute : MachineState → Effects)
    (cpu : MachineState) (world : World) (post : MachineState → Prop) :
    cpuWorldTransition execute ⟨cpu,world⟩ (fun t => post t.cpu) = (execute cpu).All post := rfl

/-- A finite CPU block lifts to a world transition that implements its effects.
The final CPU reaches its declared boundary with the external state retained. -/
theorem runsWith_world {World : Type} (execute : MachineState → Effects)
    (transition : WorldState World → (WorldState World → Prop) → Prop)
    (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : World)
    (hstep : ∀ cpu world goal,
      (execute cpu).All (fun next => goal (WorldState.mk next world)) →
      transition ⟨cpu,world⟩ goal)
    (h : runsWith execute stop post fuel cpu) :
    Eventually transition
      (fun s => s.cpu.pc = stop ∧ post s.cpu ∧ s.world = world) ⟨cpu,world⟩ := by
  induction fuel generalizing cpu with
  | zero =>
    by_cases hs : cpu.pc = stop
    · exact .done _ ⟨hs,by simpa only [runsWith,hs,↓reduceIte] using h,rfl⟩
    · simp only [runsWith,hs,↓reduceIte] at h
  | succ n ih =>
    by_cases hs : cpu.pc = stop
    · exact .done _ ⟨hs,by simpa only [runsWith,hs,↓reduceIte] using h,rfl⟩
    · have heffects : (execute cpu).All (runsWith execute stop post n) := by
        simpa only [runsWith,hs,↓reduceIte] using h
      apply step_cps
      apply hstep
      exact effects_all_mono _ _ _ (fun next hnext => ih next hnext) heffects

/-- CPU-only execution exposes external actions as unsupported boundaries. -/
def optionalCpuEngine (cpuStep : MachineState → Option Effects) (s : MachineState) : Effects :=
  match cpuStep s with
  | some effects => effects
  | none => .unimplemented "external action requires its world transition"

/-- The world dispatcher uses the exact CPU effects wherever those are supplied. -/
def worldWithCpu {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (s : WorldState World) (post : WorldState World → Prop) : Prop :=
  match cpuStep s.cpu with
  | some effects => effects.All (fun cpu => post ⟨cpu,s.world⟩)
  | none => external s post

theorem optionalCpuEngine_some (cpuStep : MachineState → Option Effects) (s : MachineState)
    (effects : Effects) (h : cpuStep s = some effects) : optionalCpuEngine cpuStep s = effects := by
  simp only [optionalCpuEngine,h]

theorem worldWithCpu_step {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (cpu : MachineState) (world : World) (goal : WorldState World → Prop)
    (h : (optionalCpuEngine cpuStep cpu).All (fun next => goal ⟨next,world⟩)) :
    worldWithCpu cpuStep external ⟨cpu,world⟩ goal := by
  cases hs : cpuStep cpu with
  | none => simp only [optionalCpuEngine,hs,Effects.All] at h
  | some effects => simpa only [optionalCpuEngine,worldWithCpu,hs] using h

/-- Existing finite CPU block proofs execute within the external-world model. -/
theorem runsWith_optional_world {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (stop : Int64) (post : MachineState → Prop) (fuel : Nat)
    (cpu : MachineState) (world : World)
    (h : runsWith (optionalCpuEngine cpuStep) stop post fuel cpu) :
    Eventually (worldWithCpu cpuStep external)
      (fun s => s.cpu.pc = stop ∧ post s.cpu ∧ s.world = world) ⟨cpu,world⟩ := by
  exact runsWith_world (optionalCpuEngine cpuStep) (worldWithCpu cpuStep external)
    stop post fuel cpu world (worldWithCpu_step cpuStep external) h

end Mochi.Machine.Mmap
