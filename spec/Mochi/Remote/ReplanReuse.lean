import Mochi.Remote.WriteLane

/-! Exact reuse without changing the commit order. The one-sided answer condition
does not require the commutation of two appends. It must, however, concern the
complete value being reused; disjoint file writes do not imply that a plan's
allocated ids stay unchanged. -/
namespace Mochi.Remote.ReplanReuse
open ReadLane

theorem old_after_ansR {Q A : Type} {old : Nat → Q → A}
    {advance : Nat → A → Nat} {r : Q} (pre : List Q)
    (h : ∀ w ∈ pre, ∀ g, old (advance g (old g w)) r = old g r) (g : Nat) :
    old (gen old advance pre g) r = old g r := by
  induction pre generalizing g with
  | nil => rfl
  | cons w ws ih =>
    simp only [gen]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h w (List.mem_cons_self ..)]

/-- Exact retained analysis, with only the continuation evaluated on the current
state. The continuation includes allocation, reporting and policy, not just bytes
written to the store. -/
def resume {S D A : Type} (analyse : S → D) (finish : S → D → A)
    (saved : D) (current : S) (same : Bool) : A :=
  finish current (if same then saved else analyse current)

theorem resume_eq {S D A : Type} (analyse : S → D) (finish : S → D → A)
    (saved : D) (current : S) (same : Bool)
    (h : same = true → saved = analyse current) :
    resume analyse finish saved current same = finish current (analyse current) := by
  cases same with
  | false => rfl
  | true => simp only [resume, ↓reduceIte, h rfl]

/-- Fresh allocation is a global read even when two edits use different paths. -/
theorem allocation_moves :
    let old : Nat → String → Nat := fun next _ => next
    let advance : Nat → Nat → Nat := fun next _ => next + 1
    old (gen old advance ["a"] 10) "b" ≠ old 10 "b" := by
  decide

end Mochi.Remote.ReplanReuse
