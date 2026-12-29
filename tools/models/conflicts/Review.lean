import Veil.Core.Tools.Synthesizer.Soundness
import Mochi.Impl.Agent.Resolve

namespace Mochi.Impl.Agent.ReviewModel
open Mochi.Forge

structure Flagged where
  change : Change R
  witnesses : List (ChangeId × List Path)

structure History where
  source : Repo.Src
  changes : List (Change R)
  main : List ChangeId

/-- A review is a fact about a fixed landing and its original witnesses.
This projection allows arbitrary edits and replacement at stable paths. -/
def closed (f : Flagged) (s : History) : Prop :=
  (resolvedBy s.source s.changes s.main f.change f.witnesses).isSome = true

structure Extension (f : Flagged) (s t : History) : Prop where
  changes : ∀ c ∈ s.changes, c ∈ t.changes
  main : ∀ i ∈ s.main, i ∈ t.main
  seen : ∀ a b, reachB (depPairs s.changes) a b = true → reachB (depPairs t.changes) a b = true
  paths : ∀ k p, keyPath s.source k = some p → keyPath t.source k = some p
  retired : ∀ x ∈ f.witnesses, ∀ k ∈ x.2, liveKey s.source k = false → liveKey t.source k = false

/-- Start at a covering review. Failed reviews and worker loss can stutter. -/
def system : Veil.RelationalTransitionSystem Flagged History Unit where
  assumptions _ := True
  init f s := ∃ r ∈ s.changes, r.id ∈ s.main ∧
    reachB (depPairs s.changes) r.id f.change.id = true ∧
    (∀ x ∈ f.witnesses, reachB (depPairs s.changes) r.id x.1 = true) ∧
    ∀ x ∈ f.witnesses, ∀ k ∈ x.2, Reviewed s.source r.reads k
  tr f s _ t := Extension f s t

theorem never_reopen : system.Invariant closed := by
  apply Veil.RelationalTransitionSystem.invariant_of_inductive
  · rintro f s _ ⟨r, hr, hm, hc, hs, reads⟩
    exact reviewed_closes hr hm hc hs reads
  · intro f s _ t _ ih step
    obtain ⟨_, done⟩ := Option.isSome_iff_exists.mp ih
    change Extension f s t at step
    exact resolution_persists done step.changes step.main step.seen step.paths step.retired

#print axioms never_reopen
end Mochi.Impl.Agent.ReviewModel

