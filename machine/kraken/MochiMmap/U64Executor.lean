module

public import MochiMmap.Executor

@[expose] public section
namespace Mochi.Machine.Mmap

/-- Runtime summaries leave the shim's own instruction semantics intact. -/
structure U64Executor (execute : MachineState → Effects) (base : Int64) : Prop where
  code : ∀ d : MachineData, ∀ pc : Nat, pc < 134 →
    execute ⟨d, base + .ofNat pc⟩ = stepWith fetchC ⟨d, base + .ofNat pc⟩
  tail : ∀ d : MachineData,
    execute ⟨d, base + 324⟩ = stepWith fetchC ⟨d, base + 324⟩

theorem U64Executor.base (base : Int64) : U64Executor (stepWith fetchC) base :=
  ⟨fun _ _ _ => rfl, fun _ => rfl⟩

theorem U64Executor.start {execute : MachineState → Effects} {base : Int64}
    (h : U64Executor execute base) (d : MachineData) :
    execute ⟨d, base⟩ = stepWith fetchC ⟨d, base⟩ := by
  simpa using h.code d 0 (by decide)

theorem U64Executor.runtime (base entry : Int64) (runtime : MachineState → Effects)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ entry)
    (ht : base + 324 ≠ entry) : U64Executor (withRuntime entry runtime) base :=
  ⟨fun d pc hp => withRuntime_code entry runtime ⟨d, base + .ofNat pc⟩ (hs pc hp),
   fun d => withRuntime_code entry runtime ⟨d, base + 324⟩ ht⟩

end Mochi.Machine.Mmap
