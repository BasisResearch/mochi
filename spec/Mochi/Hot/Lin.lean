import Mochi.Spec.Version
import Mochi.Hot.Index

/-!
# The linearity bits of `main`, computed by a running frontier

`frontierList` is the frontier of a landing prefix (`frontierList_iff`), and
`linBits` computes, per position, whether every head before it is one of its
dependencies (`linBits_get`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

variable {R : Registry}

def depsOf (st : FState) (i : ChangeId) : List ChangeId := ((st.changes[i]?).map (·.deps)).getD []

/-- The heads after landing `L` in order. -/
def frontierList (deps : ChangeId → List ChangeId) (L : List ChangeId) : List ChangeId :=
  L.foldl (fun F i => i :: F.filter (fun h => !(deps i).contains h)) []

/-- Per position of `main`: every head before it is one of its dependencies. -/
def linBits (st : FState) : Array Bool :=
  (st.main.toList.foldl (fun (p : List ChangeId × Array Bool) i =>
    (i :: p.1.filter (fun h => !(depsOf st i).contains h),
     p.2.push (p.1.all fun h => (depsOf st i).contains h))) ([], #[])).2

theorem frontierList_iff {r : Repo R} (hi : r.Inv) (ho : r.Ordered) (deps : ChangeId → List ChangeId)
    (hdeps : ∀ c ∈ r.store, c.id ∈ r.main → deps c.id = c.deps) {k : Nat} (hk : k ≤ r.main.length)
    (x : ChangeId) : x ∈ frontierList deps (r.main.take k) ↔ x ∈ (r.upto k).frontier := by
  induction k generalizing x with
  | zero =>
    simp only [List.take_zero, frontierList, List.foldl_nil, List.not_mem_nil, false_iff]
    intro h
    have := (mem_frontier.1 h).1
    simp [Repo.upto] at this
  | succ k ih =>
    have hkl : k < r.main.length := by omega
    obtain ⟨c, hc, he⟩ := hi.mainIn _ (List.getElem_mem hkl)
    have htake : r.main.take (k + 1) = r.main.take k ++ [c.id] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkl, he]; rfl
    have hd : deps c.id = c.deps := hdeps c hc (he ▸ List.getElem_mem hkl)
    rw [frontier_upto_succ hi ho hkl hc he.symm x, htake]
    simp only [frontierList, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [List.mem_cons, List.mem_filter, ih (by omega), hd]
    have hc' : ∀ y, ((c.deps.contains y = false) ↔ y ∉ c.deps) := fun y => by simp
    simp only [Bool.not_eq_true', hc']
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact .inr h
      · exact .inl ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | h)
      · exact .inr ⟨h1, h2⟩
      · exact .inl h

/-- The frontier fold step. -/
private def fstep (deps : ChangeId → List ChangeId) (F : List ChangeId) (i : ChangeId) : List ChangeId :=
  i :: F.filter (fun h => !(deps i).contains h)

/-- The bits from a start frontier. -/
private def bitsList (deps : ChangeId → List ChangeId) : List ChangeId → List ChangeId → List Bool
  | _, [] => []
  | F, i :: L => (F.all fun h => (deps i).contains h) :: bitsList deps (fstep deps F i) L

private theorem fold_snd (deps : ChangeId → List ChangeId) (L : List ChangeId) (F : List ChangeId)
    (bs : Array Bool) :
    (L.foldl (fun (p : List ChangeId × Array Bool) i =>
      (i :: p.1.filter (fun h => !(deps i).contains h),
       p.2.push (p.1.all fun h => (deps i).contains h))) (F, bs)).2
      = bs ++ (bitsList deps F L).toArray := by
  induction L generalizing F bs with
  | nil => simp [bitsList]
  | cons i L ih =>
    rw [List.foldl_cons, ih]
    simp [bitsList, fstep]

private theorem bitsList_get (deps : ChangeId → List ChangeId) (L : List ChangeId) (F : List ChangeId)
    {k : Nat} (hk : k < L.length) :
    (bitsList deps F L)[k]? = some ((L.take k |>.foldl (fstep deps) F).all
      fun h => (deps L[k]).contains h) := by
  induction L generalizing F k with
  | nil => simp at hk
  | cons i L ih =>
    cases k with
    | zero => simp [bitsList]
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [bitsList, List.getElem?_cons_succ, List.take_succ_cons, List.foldl_cons,
        List.getElem_cons_succ]
      exact ih _ (by omega)

theorem linBits_get (st : FState) {k : Nat} (hk : k < st.main.toList.length) :
    (linBits st)[k]? = some ((frontierList (depsOf st) (st.main.toList.take k)).all
      fun h => (depsOf st st.main.toList[k]).contains h) := by
  unfold linBits
  rw [fold_snd]
  simp only [Array.empty_append, List.getElem?_toArray]
  rw [bitsList_get _ _ _ hk]
  rfl
