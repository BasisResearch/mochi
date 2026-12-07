import Mochi.Impl.Store
import Mochi.Lines.Compact

/-!
# Compaction in the store (C11, statements)

The store-level side of `Lines/Compact.lean`. mochi's horizon is a landed
change `h` (`docs/plan-m1-core.md`, C11): the compacted head drops lines
deleted by `h` or its ancestors, and a change may enter the store only if its
base has `h` in its ancestry.

* `horizonGate` (spec of the check `snapshot --on N` and `merge` will run)
  and `gate_refuses_old` (proved): the gate refuses exactly the bases with
  neither `h` nor a descendant of `h` among them, with `rebaseError`.
* `HeadEqContentCompact`: `head_eq_content` restated for a compacted head:
  compacting dead lines of the head snapshot leaves what it denotes equal to
  the Level A content. False as stated, since a store head's lines need not be
  a history (`head_eq_content_compact_false`, proved, `Impl/Proof/Compact.lean`);
  `head_eq_content_compact_of_hist` (proved) adds that hypothesis.
-/

namespace Mochi.Impl

open Mochi.Lines Mochi.Lines.Incr

/-- The error for a base older than the horizon. -/
def rebaseError (n h : ChangeId) : String :=
  s!"change {n} is behind the compaction horizon (change {h}): snapshot on change {h} or later, then rebase"

/-- The horizon gate on a new change `n` with dependencies `deps`, given each
change's strict ancestors `anc`: with a horizon `h`, some dependency must be
`h` or have `h` among its ancestors. -/
def horizonGate (anc : ChangeId → List ChangeId) (h : Option ChangeId) (deps : List ChangeId)
    (n : ChangeId) : Except String Unit :=
  match h with
  | none => .ok ()
  | some h => if deps.any (fun d => d == h || (anc d).contains h) then .ok () else .error (rebaseError n h)

/-- The gate refuses exactly the bases older than the horizon. -/
theorem gate_refuses_old (anc : ChangeId → List ChangeId) (h n : ChangeId) (deps : List ChangeId) :
    horizonGate anc (some h) deps n = .error (rebaseError n h) ↔ ∀ d ∈ deps, d ≠ h ∧ h ∉ anc d := by
  show (if deps.any (fun d => d == h || (anc d).contains h) then (Except.ok () : Except String Unit) else Except.error (rebaseError n h)) = _ ↔ _
  by_cases hb : deps.any (fun d => d == h || (anc d).contains h) = true
  · rw [if_pos hb]
    simp only [reduceCtorEq, false_iff]
    intro hall
    obtain ⟨d, hd, hd'⟩ := List.any_eq_true.1 hb
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hd'
    exact hd'.elim (hall d hd).1 (hall d hd).2
  · rw [if_neg hb]
    simp only [true_iff]
    intro d hd
    have : ¬ (d == h || (anc d).contains h) = true := fun hc => hb (List.any_eq_true.2 ⟨d, hd, hc⟩)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, not_or] at this
    exact this

/-- `head_eq_content` for a compacted head: dropping dead lines from the head
snapshot of a reachable store keeps what it denotes equal to the content. -/
def HeadEqContentCompact : Prop :=
  ∀ {s : EStore}, EStore.Run EStore.init s → ∀ (k : String) (ks : List String) (X : List OpId)
    (d : Lines.Doc), (∀ x ∈ X, Dead (s.head.get (k :: ks)).asLines.ops x) →
    ((G.compact X (s.head.get (k :: ks)).asLines.g).Denotes d ↔
      Store.Graggle.Denotes (s.repo.content (k :: ks)) d)

end Mochi.Impl
