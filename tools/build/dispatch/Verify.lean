import Veil.Core.Tools.Synthesizer.Soundness
import Dispatch

namespace Mochi.Build

def dispatch : Veil.RelationalTransitionSystem Graph State (Nat × Nat) where
  assumptions := fun _ => True
  init := fun _ s => s = empty
  tr := fun g s a t => Step g s a.1 a.2 t

theorem publication : dispatch.Invariant Sound := by
  apply Veil.RelationalTransitionSystem.invariant_of_inductive
  · intro g s _ hs
    change s = empty at hs
    exact hs.symm ▸ initial g
  · intro g s a t _ h step
    exact (preserves (g := g) (k := a.1) (w := a.2) step h).1

#print axioms publication
end Mochi.Build
