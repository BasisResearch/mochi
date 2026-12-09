import Mochi.Hot.Past

/-!
# C27 E4b: the past of a change, with a checked store order

`pastOf` (one backward pass) equals `reachB` when every change's dependencies
come before it in store order. Stores made by `mochi` commands have that order
(`Hot/StoreOrd.lean`); a store from elsewhere (an import) is checked once
(`ordGo`, `ordGo_sound`), and when the check fails `inPastQ` falls back to
`reachB`. `pastQ_eq`: either way it is `reachB` on the store's dependency
pairs.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

/-- Each element's dependencies are in `s` or before it in the list. -/
def ordGo (deps : ChangeId → List ChangeId) : Std.HashSet ChangeId → List ChangeId → Bool
  | _, [] => true
  | s, i :: L => (deps i).all s.contains && ordGo deps (s.insert i) L

theorem ordGo_sound (deps : ChangeId → List ChangeId) : ∀ (L : List ChangeId) (s : Std.HashSet ChangeId),
    ordGo deps s L = true → ∀ j (hj : j < L.length), ∀ d ∈ deps L[j], s.contains d = true ∨ d ∈ L.take j
  | [], _, _, j, hj, _, _ => absurd hj (by simp)
  | i :: L, s, h, j, hj, d, hd => by
    simp only [ordGo, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    cases j with
    | zero => exact .inl (h0 d hd)
    | succ k =>
      rcases ordGo_sound deps L (s.insert i) h1 k (by simp at hj; omega) d hd with h | h
      · rw [Std.HashSet.contains_insert] at h
        rcases Bool.or_eq_true_iff.1 h with h | h
        · right; simp at h; subst h; simp
        · exact .inl h
      · right; simp [List.take_succ_cons, h]

/-- The causal past of `a` as a set, when the store order checked out (`ok`).
Data, not a function: computed once where it is bound. -/
def pastQ (st : FState) (ok : Bool) (a : ChangeId) : Option (Std.HashSet ChangeId) :=
  if ok then some (pastOf (depsOf st) st.storeOrder.toList a) else none

/-- Is `b` in the causal past of `a`: the set when there is one, else `reachB`. -/
def inPastQ (st : FState) (a : ChangeId) (q : Option (Std.HashSet ChangeId)) (b : ChangeId) : Bool :=
  match q with
  | some s => s.contains b
  | none => reachB (depPairs (Forge.Thin.storeOfT st)) a b

/-- The store-order check of the loaded state. -/
def ordOK (st : FState) : Bool := ordGo (depsOf st) {} st.storeOrder.toList

theorem ordOK_hord {st : FState} (h : ordOK st = true) :
    ∀ j (hj : j < st.storeOrder.toList.length), ∀ d ∈ depsOf st st.storeOrder.toList[j],
      d ∈ st.storeOrder.toList.take j := by
  intro j hj d hd
  rcases ordGo_sound _ _ _ h j hj d hd with h | h
  · simp at h
  · exact h

/-- **The past set is `reachB`,** whatever the check says. -/
theorem pastQ_eq {st : FState} (I : st.Inv) {a : ChangeId} (ha : a ∈ st.storeOrder.toList) :
    inPastQ st a (pastQ st (ordOK st) a) = reachB (depPairs (Forge.Thin.storeOfT st)) a := by
  funext b
  unfold inPastQ pastQ
  cases hk : ordOK st with
  | false => rfl
  | true => exact (reachB_pastOf_of_ord I (ordOK_hord hk) ha b).symm

end Mochi.Impl.Agent
