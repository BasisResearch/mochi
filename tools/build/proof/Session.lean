import Veil.Core.Tools.ModelChecker.TransitionSystem
import Mochi.BuildCache.Sound

namespace Mochi.BuildCache.Sound.Session
variable {I K A D : Type} (produce : K → A → Prop) (digest : A → D)

/-- An attempt id includes the session generation. Only a completed
Lake job with its trace can add a private result. -/
structure Snapshot (I K A D : Type) where
  cache : State K A D
  ready : I → K → A → Prop

inductive Action (I K A : Type)
  | complete (id : I) (key : K) (bytes : A)
  | publish (id : I) (key : K) (bytes : A)
  | discard

/-- Compiler output, cancellation and loss cannot introduce ready entries.
The coordinator can publish only a result from a matching attempt. -/
def system : Veil.RelationalTransitionSystem Unit (Snapshot I K A D) (Action I K A) where
  assumptions _ := True
  init _ s := (∀ i k a, ¬ s.ready i k a) ∧ Reach produce digest s.cache
  tr _ s e t :=
    (∀ i k a, t.ready i k a → s.ready i k a ∨
      (e = .complete i k a ∧ produce k a)) ∧
    match e with
    | .publish i k a => s.ready i k a ∧
        ∀ j d, t.cache.index j = some d →
          s.cache.index j = some d ∨ (j = k ∧ d = digest a)
    | _ => ∀ j d, t.cache.index j = some d → s.cache.index j = some d

theorem refines {s : Snapshot I K A D} (r : (system produce digest).reachable () s) :
    (∀ i k a, s.ready i k a → produce k a) ∧ Reach produce digest s.cache := by
  induction r with
  | init _ _ h => exact ⟨fun i k a ha => (h.1 i k a ha).elim, h.2⟩
  | step s t _ h ih =>
    obtain ⟨e, add, write⟩ := h
    constructor
    · intro i k a ha
      exact (add i k a ha).elim (ih.1 i k a) (fun done => done.2)
    · apply Reach.next ih.2
      cases e with
      | publish i k a => exact .commit k a (ih.1 i k a write.1) write.2
      | discard => exact .restrict write
      | complete => exact .restrict write

theorem keySound [DecidableEq D] (build : K → A)
    (trusted : ∀ k b, produce k b → b = build k)
    (integrity : ∀ a b, digest a = digest b → a = b)
    {s : Snapshot I K A D} (r : (system produce digest).reachable () s) :
    ∀ k a, fetch digest s.cache k = some a → a = build k :=
  key_sound build trusted integrity (refines produce digest r).2

#print axioms keySound
end Mochi.BuildCache.Sound.Session
