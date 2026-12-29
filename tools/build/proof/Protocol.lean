import Veil.Core.Tools.ModelChecker.TransitionSystem
import Mochi.BuildCache.Sound

namespace Mochi.BuildCache.Sound
variable {K A D : Type} (produce : K → A → Prop) (digest : A → D)

inductive Event (K A : Type)
  | publish (key : K) (value : A)
  | gc
  | retain

/-- Staging, pin and transfer all project to retain, including aborted uploads.
The payload maps are allowed to change at every transition. -/
def protocol : Veil.RelationalTransitionSystem Unit (State K A D) (Event K A) where
  assumptions _ := True
  init _ s := ∀ k, s.index k = none
  tr _ s e t := match e with
    | .publish k a => produce k a ∧
        ∀ j d, t.index j = some d → (j = k ∧ d = digest a) ∨ s.index j = some d
    | .gc => ∀ j d, t.index j = some d → s.index j = some d
    | .retain => t.index = s.index

theorem refine {s : State K A D}
    (r : (protocol produce digest).reachable () s) : Reach produce digest s := by
  induction r with
  | init _ _ h => exact .empty h
  | step s t _ h ih =>
    apply Reach.next ih
    obtain ⟨event, effect⟩ := h
    cases event with
    | publish k a =>
      change produce k a ∧ _ at effect
      exact .commit k a effect.1 fun j d e => (effect.2 j d e).symm
    | gc => exact .restrict effect
    | retain =>
      change t.index = s.index at effect
      exact .restrict fun _ _ e => by rwa [effect] at e

theorem invariant_hits [DecidableEq D] (build : K → A)
    (trusted : ∀ k b, produce k b → b = build k)
    (integrity : ∀ a b, digest a = digest b → a = b)
    {s : State K A D} (r : (protocol produce digest).reachable () s) :
    ∀ k a, fetch digest s k = some a → a = build k :=
  key_sound build trusted integrity (refine produce digest r)

#print axioms invariant_hits
end Mochi.BuildCache.Sound
