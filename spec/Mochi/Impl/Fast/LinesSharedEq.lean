import Mochi.Impl.Fast.LinesOrderCache

namespace Mochi.Impl.Fast.FL

def sharedListDecEq {α : Type} [DecidableEq α] (as bs : List α) : Decidable (as = bs) :=
  withPtrEqDecEq as bs fun _ =>
    match as, bs with
    | [], [] => .isTrue rfl
    | [], _ :: _ => .isFalse (by intro h; cases h)
    | _ :: _, [] => .isFalse (by intro h; cases h)
    | a :: rest, b :: tail =>
      if h : a = b then
        match sharedListDecEq rest tail with
        | .isTrue ht => .isTrue (by cases h; cases ht; rfl)
        | .isFalse ht => .isFalse (by intro h; exact ht (List.cons.inj h).2)
      else .isFalse (by intro he; exact h (List.cons.inj he).1)
termination_by structural as

def sharedListEq {α : Type} [DecidableEq α] (as bs : List α) : Bool :=
  @decide (as = bs) (sharedListDecEq as bs)

theorem sharedListEq_true {α : Type} [DecidableEq α] (as bs : List α) :
    sharedListEq as bs = true ↔ as = bs := by
  simp only [sharedListEq, decide_eq_true_eq]

open Std.DTreeMap.Internal in
def sharedTreeDecEq {β : Type} [DecidableEq β]
    (a b : Impl Nat (fun _ => β)) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ =>
    match a, b with
    | .leaf, .leaf => .isTrue rfl
    | .leaf, .inner .. => .isFalse (by intro h; cases h)
    | .inner .., .leaf => .isFalse (by intro h; cases h)
    | .inner n k v l r, .inner n' k' v' l' r' =>
      if hn : n = n' then
        if hk : k = k' then
          if hv : v = v' then
            match sharedTreeDecEq l l' with
            | .isFalse hl => .isFalse (by intro he; cases he; exact hl rfl)
            | .isTrue hl => match sharedTreeDecEq r r' with
              | .isFalse hr => .isFalse (by intro he; cases he; exact hr rfl)
              | .isTrue hr => .isTrue (by cases hn; cases hk; cases hv; cases hl; cases hr; rfl)
          else .isFalse (by intro he; cases he; exact hv rfl)
        else .isFalse (by intro he; cases he; exact hk rfl)
      else .isFalse (by intro he; cases he; exact hn rfl)
termination_by structural a

def sharedMapEq {β : Type} [DecidableEq β] (a b : NMap β) : Bool :=
  @decide (a.inner.inner = b.inner.inner) (sharedTreeDecEq a.inner.inner b.inner.inner)

theorem sharedMapEq_true {β : Type} [DecidableEq β] (a b : NMap β) :
    sharedMapEq a b = true ↔ a = b := by
  simp only [sharedMapEq, decide_eq_true_eq]
  constructor
  · intro h
    cases a with | mk ai =>
      cases b with | mk bi =>
        cases ai
        cases bi
        cases h
        rfl
  · intro h; cases h; rfl

def sharedSetEq (a b : NSet) : Bool := sharedMapEq a.inner b.inner

theorem sharedSetEq_true (a b : NSet) : sharedSetEq a b = true ↔ a = b := by
  simp only [sharedSetEq, sharedMapEq_true]
  constructor
  · intro h; cases a; cases b; cases h; rfl
  · intro h; cases h; rfl

#print axioms sharedListEq_true
#print axioms sharedMapEq_true
#print axioms sharedSetEq_true
end Mochi.Impl.Fast.FL
