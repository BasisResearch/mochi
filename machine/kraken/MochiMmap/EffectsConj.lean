import MochiMmap.Executor

namespace Mochi.Machine.Mmap

/-- Complete effects preserve the conjunction of independently proved
functional results and ambient live-resource invariants. -/
theorem effects_all_conj (effects : Effects) : ∀ P Q : MachineState → Prop,
    effects.All P → effects.All Q → effects.All (fun t => P t ∧ Q t) := by
  induction effects with
  | done t => intro P Q hp hq; exact ⟨hp,hq⟩
  | unimplemented => intro P Q hp _; exact hp
  | gp_unaligned => intro P Q hp _; exact hp
  | nonmem_load => intro P Q hp _; exact hp
  | nonmem_store => intro P Q hp _; exact hp
  | undefined cont ih => intro P Q hp hq v; exact ih v P Q (hp v) (hq v)
  | require_read_access p w cont ih => intro P Q hp hq; exact ih () P Q hp hq
  | require_write_access p w cont ih => intro P Q hp hq; exact ih () P Q hp hq
  | require_exec_access p cont ih => intro P Q hp hq; exact ih () P Q hp hq


/-- A complete effects tree has a result satisfying its postcondition.
Undefined choices have an explicit inhabitant in the pinned machine model. -/
theorem effects_all_witness (effects : Effects) : ∀ P : MachineState → Prop,
    effects.All P → ∃ t, P t := by
  induction effects with
  | done t => intro P hp; exact ⟨t,hp⟩
  | unimplemented => intro P hp; exact False.elim hp
  | gp_unaligned => intro P hp; exact False.elim hp
  | nonmem_load => intro P hp; exact False.elim hp
  | nonmem_store => intro P hp; exact False.elim hp
  | @undefined α supported cont ih =>
    intro P hp
    let value : α := @NondetSupportingType.from_hash α supported 0
    exact ih value P (hp value)
  | require_read_access p w cont ih => intro P hp; exact ih () P hp
  | require_write_access p w cont ih => intro P hp; exact ih () P hp
  | require_exec_access p cont ih => intro P hp; exact ih () P hp

/-- Every total finite CPU block has an inhabited final postcondition. -/
theorem runsWith_witness (execute : MachineState → Effects) (stop : Int64)
    (post : MachineState → Prop) (fuel : Nat) (s : MachineState)
    (h : runsWith execute stop post fuel s) : ∃ t, t.pc = stop ∧ post t := by
  induction fuel generalizing s with
  | zero =>
    by_cases hs : s.pc = stop
    · exact ⟨s,hs,by simpa only [runsWith,hs,↓reduceIte] using h⟩
    · simp only [runsWith,hs,↓reduceIte] at h
  | succ n ih =>
    by_cases hs : s.pc = stop
    · exact ⟨s,hs,by simpa only [runsWith,hs,↓reduceIte] using h⟩
    · have he : (execute s).All (runsWith execute stop post n) := by
        simpa only [runsWith,hs,↓reduceIte] using h
      obtain ⟨t,ht⟩ := effects_all_witness (execute s) (runsWith execute stop post n) he
      exact ih t ht

end Mochi.Machine.Mmap
