import Mochi.Hot.TabI

/-! Consume a certified flat table when checking the same loaded head.
Missing entries and merged heads use the original reader. In particular,
absence from the sparse table never certifies a conflict. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast

/-- A present entry proves flattenability of this file in this exact head. -/
def headFileCleanTab (st : FState) (tab : Option TabI) (f : Nat) : Bool :=
  match tab with
  | some t => if st.headIs = some t.c then
      match t.m[f]? with
      | some _ => true
      | none => headClean st (fileKey f)
    else headClean st (fileKey f)
  | none => headClean st (fileKey f)

theorem headFileCleanTab_eq {st : FState} (I : st.Inv) (tab : Option TabI)
    (ht : TabIFor st tab) (f : Nat) :
    headFileCleanTab st tab f = headClean st (fileKey f) := by
  cases tab with
  | none => rfl
  | some t =>
    simp only [headFileCleanTab]
    split
    · next hc =>
      cases hm : t.m[f]? with
      | none => rfl
      | some ids =>
        have hf := ht t rfl f ids hm
        change true = (FL.flatten st.env (st.head.get (fileKey f)).asLines).isSome
        rw [(I.headIs t.c hc).2 (fileKey f)]
        change true = (flatOf st t.c f).isSome
        rw [hf]
        rfl
    · rfl

theorem headFileCleanTab_hit (st : FState) (t : TabI) (f : Nat)
    (hc : st.headIs = some t.c) {ids : List Nat} (hm : t.m[f]? = some ids) :
    headFileCleanTab st (some t) f = true := by
  simp only [headFileCleanTab, hc, ↓reduceIte, hm]

#print axioms headFileCleanTab_eq
#print axioms headFileCleanTab_hit
end Mochi.Impl.Agent
