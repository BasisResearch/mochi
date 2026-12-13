import MochiMmap.EffectsConj

namespace Mochi.Machine.Mmap

/-- Every effects tree in a finite execution prefix is admitted by the
machine model. A reached caller return ends the prefix immediately. -/
def safeForWith (execute : MachineState → Effects) (stop : Int64) :
    Nat → MachineState → Prop
  | 0, _ => True
  | n+1, s => if s.pc = stop then True else
      (execute s).All (safeForWith execute stop n)

/-- Finite total correctness supplies safety for every prefix length. -/
theorem runsWith_safeFor (execute : MachineState → Effects) (stop : Int64)
    (post : MachineState → Prop) (fuel : Nat) (s : MachineState)
    (h : runsWith execute stop post fuel s) :
    ∀ count, safeForWith execute stop count s := by
  intro count
  induction count generalizing fuel s with
  | zero => trivial
  | succ count ih =>
    by_cases hs : s.pc = stop
    · simp only [safeForWith, hs, ↓reduceIte]
    · cases fuel with
      | zero => simp only [runsWith, hs, ↓reduceIte] at h
      | succ fuel =>
        have he : (execute s).All (runsWith execute stop post fuel) := by
          simpa only [runsWith, hs, ↓reduceIte] using h
        simp only [safeForWith, hs, ↓reduceIte]
        exact effects_all_mono _ _ _ (fun t ht => ih fuel t ht) he

/-- The original fetched-instruction predicate supplies the same prefix safety. -/
theorem returns_safeFor (stop : Int64) (post : MachineState → Prop)
    (fuel : Nat) (s : MachineState) (h : returns stop post fuel s) :
    ∀ count, safeForWith step stop count s := by
  have hbase := runsWith_base fetch stop post fuel s
  have hstep : stepWith fetch = step := funext stepWith_base
  rw [hstep, returnsWith_base] at hbase
  exact runsWith_safeFor step stop post fuel s (hbase.symm ▸ h)

/-- A proved normal return has an inhabited final machine state. -/
theorem returns_witness (stop : Int64) (post : MachineState → Prop)
    (fuel : Nat) (s : MachineState) (h : returns stop post fuel s) :
    ∃ t, t.pc = stop ∧ post t := by
  have hbase := runsWith_base fetch stop post fuel s
  have hstep : stepWith fetch = step := funext stepWith_base
  rw [hstep, returnsWith_base] at hbase
  exact runsWith_witness step stop post fuel s (hbase.symm ▸ h)

end Mochi.Machine.Mmap
