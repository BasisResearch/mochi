import Mochi.Spec.Facts
import Mochi.Impl.Fast.SnapshotB

/-! A checked publication is a transition between readable numbered roots.
Policy sees the complete protected input. A failed proposal has no visible effect.
Clients consume Step, independently of the planner and log encoding. -/
namespace Mochi.Publication
open LeanFacts

abbrev Image := List (Path × Tree.Kind × ByteArray)

structure Root where
  tip : ChangeId
  image : Image
  rest : List ChangeId := []
  deriving DecidableEq

/-- The requested checkout, independently of the candidate produced by the planner. -/
structure Intent where
  base : ChangeId
  wanted : Image

def source (im : Image) : Image :=
  im.filter fun f => f.1.head? == some "spec"

def Step (check : Image → Image → Prop) (a : Root) (q : Intent) (b : Root) : Prop :=
  q.base = a.tip ∧ b.image = q.wanted ∧ check (source a.image) (source b.image)

/-- A rejected proposal leaves both the address and the checkout available. -/
inductive Run (check : Image → Image → Prop) : Root → List Intent → Root → Prop
  | nil (a) : Run check a [] a
  | pending {a qs b} (q) : Run check a qs b → Run check a (q :: qs) b
  | publish {a q b qs c} : Step check a q b → Run check b qs c → Run check a (q :: qs) c

/-- An observation includes absence. Clients can ask about bytes, modes, or both. -/
theorem unchanged {check a qs b} (r : Run check a qs b) {α : Type} (observe : Image → α)
    (untouched : ∀ q ∈ qs, observe q.wanted = observe a.image) :
    observe b.image = observe a.image := by
  induction r with
  | nil => rfl
  | pending q _ ih => exact ih fun x h => untouched x (List.mem_cons_of_mem _ h)
  | publish h _ ih =>
    have same := (congrArg observe h.2.1).trans (untouched _ List.mem_cons_self)
    exact (ih fun x hx => (untouched x (List.mem_cons_of_mem _ hx)).trans same.symm).trans same

/-- Each accepted move is checked at its own predecessor, including after retries. -/
theorem preservation {check a qs b} (r : Run check a qs b)
    (extract : Image → Facts) (policy : Policy)
    (sound : ∀ x y, check x y → ProofGate policy (extract x) (extract y)) :
    ProofGate policy (extract (source a.image)) (extract (source b.image)) := by
  induction r with
  | nil => exact ProofGate.refl _ _
  | pending _ _ ih => exact ih
  | publish h _ ih => exact (sound _ _ h.2.2).trans ih

end Mochi.Publication
