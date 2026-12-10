import Mochi.Hot.StaleG
import Mochi.Hot.Grow

/-!
# C27-P4: the hot index, extended landing by landing

`HotIx.build` makes the writers index, the store and `main` positions and the
linear bits from the whole store: work in the size of the store, for every
landing. `HAcc` keeps them and `catchUp` adds only the changes stored and
landed since (`catchUp_good`): the writers of each path in store order (an
array per path, so a writer is appended in constant time), the positions, and
the linear bits continued from the heads where they stopped. Its lookups
answer as `HotIx.build`'s (`HAcc.Good.agree`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast

/-- Whether stored change `i` writes `p`. -/
def wr (st : FState) (i : ChangeId) (p : Path) : Bool :=
  match st.changes[i]? with
  | some o => decide (p ∈ (Forge.Thin.expandT o : Change R).writes)
  | none => false

theorem nodup_eraseDups {α} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup :=
  Mochi.Impl.TreeK.FlattenProof.nodup_eraseDups' l

/-! ## `writersIx` lists each path's writers in store order -/

theorem ins_fold (i : ChangeId) (q : Path) : ∀ (L : List Path), L.Nodup →
    ∀ (m : Std.HashMap Path (List ChangeId)),
    (L.foldl (fun m p => m.insert p (i :: m.getD p [])) m).getD q [] =
      if q ∈ L then i :: m.getD q [] else m.getD q []
  | [], _, m => by simp
  | p :: L, hn, m => by
    rw [List.foldl_cons, ins_fold i q L (List.nodup_cons.1 hn).2, Std.HashMap.getD_insert]
    by_cases hpq : p = q
    · subst hpq
      have : p ∉ L := (List.nodup_cons.1 hn).1
      simp [this]
    · have : (p == q) = false := by simp [hpq]
      have hqp : q ≠ p := Ne.symm hpq
      by_cases hq : q ∈ L <;> simp [this, hq, hqp]

theorem writersStep_getD (st : FState) (i : ChangeId) (m : Std.HashMap Path (List ChangeId)) (q : Path) :
    (writersStep st i m).getD q [] = if wr st i q then i :: m.getD q [] else m.getD q [] := by
  unfold writersStep wr
  cases st.changes[i]? with
  | none => simp
  | some o =>
    simp only
    rw [ins_fold i q _ (nodup_eraseDups _)]
    simp only [List.mem_eraseDups, decide_eq_true_eq]

theorem writersIx_getD (st : FState) (q : Path) :
    (writersIx st).getD q [] = st.storeOrder.toList.filter (wr st · q) := by
  unfold writersIx
  rw [← Array.foldr_toList]
  generalize st.storeOrder.toList = L
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.foldr_cons, writersStep_getD, ih, List.filter_cons]

/-! ## Appending writers -/

/-- Record change `i` as a writer of each path it writes, at the end. -/
def addW (st : FState) (i : ChangeId) (m : Std.HashMap Path (Array ChangeId)) :
    Std.HashMap Path (Array ChangeId) :=
  match st.changes[i]? with
  | some o => ((Forge.Thin.expandT o : Change R).writes.eraseDups).foldl
      (fun m p => m.insert p ((m.getD p #[]).push i)) m
  | none => m

theorem push_fold (i : ChangeId) (q : Path) : ∀ (L : List Path), L.Nodup →
    ∀ (m : Std.HashMap Path (Array ChangeId)),
    (L.foldl (fun m p => m.insert p ((m.getD p #[]).push i)) m).getD q #[] =
      if q ∈ L then (m.getD q #[]).push i else m.getD q #[]
  | [], _, m => by simp
  | p :: L, hn, m => by
    rw [List.foldl_cons, push_fold i q L (List.nodup_cons.1 hn).2, Std.HashMap.getD_insert]
    by_cases hpq : p = q
    · subst hpq
      have : p ∉ L := (List.nodup_cons.1 hn).1
      simp [this]
    · have : (p == q) = false := by simp [hpq]
      have hqp : q ≠ p := Ne.symm hpq
      by_cases hq : q ∈ L <;> simp [this, hq, hqp]

theorem addW_getD (st : FState) (i : ChangeId) (m : Std.HashMap Path (Array ChangeId)) (q : Path) :
    ((addW st i m).getD q #[]).toList = (m.getD q #[]).toList ++ (if wr st i q then [i] else []) := by
  unfold addW wr
  cases st.changes[i]? with
  | none => simp
  | some o =>
    simp only
    rw [push_fold i q _ (nodup_eraseDups _)]
    by_cases h : q ∈ (Forge.Thin.expandT o : Change R).writes <;> simp [List.mem_eraseDups, h]

theorem addWs_getD (st : FState) (q : Path) : ∀ (T : List ChangeId) (m : Std.HashMap Path (Array ChangeId)),
    ((T.foldl (fun m i => addW st i m) m).getD q #[]).toList = (m.getD q #[]).toList ++ T.filter (wr st · q)
  | [], m => by simp
  | i :: T, m => by
    rw [List.foldl_cons, addWs_getD st q T, addW_getD, List.filter_cons]
    cases wr st i q <;> simp

/-! ## The kept index -/

/-- One step of `linBits`: the heads after `i`, and whether `i` is linear. -/
def linStep (st : FState) (p : List ChangeId × Array Bool) (i : ChangeId) : List ChangeId × Array Bool :=
  (i :: p.1.filter (fun h => !(depsOf st i).contains h), p.2.push (p.1.all fun h => (depsOf st i).contains h))

theorem linBits_eq (st : FState) : linBits st = (st.main.toList.foldl (linStep st) ([], #[])).2 := rfl

structure HAcc where
  ix : Std.HashMap Path (Array ChangeId) := {}
  spos : Std.HashMap ChangeId Nat := {}
  mpos : Std.HashMap ChangeId Nat := {}
  fl : List ChangeId × Array Bool := ([], #[])
  nS : Nat := 0
  nM : Nat := 0

/-- The index brought up to `st`: the changes stored and landed since. -/
def HAcc.catchUp (st : FState) (a : HAcc) : HAcc :=
  let T := (st.storeOrder.extract a.nS st.storeOrder.size).toList
  let X := (st.main.extract a.nM st.main.size).toList
  { ix := T.foldl (fun m i => addW st i m) a.ix
    spos := (T.zipIdx a.nS).foldl (fun m (x, i) => m.insert x i) a.spos
    mpos := (X.zipIdx a.nM).foldl (fun m (x, i) => m.insert x i) a.mpos
    fl := X.foldl (linStep st) a.fl
    nS := st.storeOrder.size
    nM := st.main.size }

/-- The kept index's lookups. -/
def HAcc.L (a : HAcc) : HotL :=
  ⟨fun p => (a.ix.getD p #[]).toList, fun i => a.spos.getD i 0, fun i => a.mpos.getD i 0, a.fl.2⟩

/-- The kept index is `st`'s. -/
structure HAcc.Good (st : FState) (a : HAcc) : Prop where
  nS : a.nS = st.storeOrder.size
  nM : a.nM = st.main.size
  ix : ∀ p, (a.ix.getD p #[]).toList = st.storeOrder.toList.filter (wr st · p)
  spos : a.spos = storePos st
  mpos : a.mpos = mainPos st
  fl : a.fl = st.main.toList.foldl (linStep st) ([], #[])

theorem HAcc.Good.agree {st : FState} {a : HAcc} (G : a.Good st) : a.L.Agree st where
  ix p := by show (a.ix.getD p #[]).toList = (writersIx st).getD p []; rw [G.ix, writersIx_getD]
  spos i := by show a.spos.getD i 0 = (storePos st).getD i 0; rw [G.spos]
  mpos i := by show a.mpos.getD i 0 = (mainPos st).getD i 0; rw [G.mpos]
  lin := by show a.fl.2 = linBits st; rw [G.fl, linBits_eq]

theorem HAcc.good_empty {st : FState} (hs : st.storeOrder = #[]) (hm : st.main = #[]) :
    ({} : HAcc).Good st where
  nS := by rw [hs]; rfl
  nM := by rw [hm]; rfl
  ix p := by rw [hs]; simp
  spos := by unfold storePos; rw [hs]; rfl
  mpos := by unfold mainPos; rw [hm]; rfl
  fl := by rw [hm]; rfl

theorem extract_drop {α} (xs : Array α) (n : Nat) : (xs.extract n xs.size).toList = xs.toList.drop n := by
  rw [Array.toList_extract, List.extract_eq_take_drop]
  exact List.take_of_length_le (by simp)

theorem foldl_congr_mem {α β} {f g : β → α → β} : ∀ {l : List α} (b : β), (∀ b, ∀ a ∈ l, f b a = g b a) →
    l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b a (by simp)]
    exact foldl_congr_mem _ fun b x hx => h b x (List.mem_cons_of_mem _ hx)

/-- **Catching up keeps the index right**, from a state whose index it was to
any state that grew from it. -/
theorem HAcc.catchUp_good {s t : FState} {a : HAcc} (I : GInv s) (g : Grow s t) (G : a.Good s) :
    (a.catchUp t).Good t := by
  obtain ⟨T, hT⟩ := g.ord
  obtain ⟨X, hX⟩ := g.main
  have eT : (t.storeOrder.extract a.nS t.storeOrder.size).toList = T := by
    rw [extract_drop, hT, G.nS, ← Array.length_toList, List.drop_left]
  have eX : (t.main.extract a.nM t.main.size).toList = X := by
    rw [extract_drop, hX, G.nM, ← Array.length_toList, List.drop_left]
  have hwr : ∀ i ∈ s.storeOrder.toList, ∀ p, wr t i p = wr s i p := by
    intro i hi p
    obtain ⟨o, ho⟩ := contains_iff_get.1 ((I.ordMem i).1 hi)
    unfold wr; rw [g.chg i o ho, ho]
  have hdeps : ∀ i ∈ s.main.toList, depsOf t i = depsOf s i := by
    intro i hi
    obtain ⟨o, ho⟩ := contains_iff_get.1 (I.mainReg i hi)
    unfold depsOf; rw [g.chg i o ho, ho]
  unfold HAcc.catchUp
  simp only [eT, eX]
  refine ⟨rfl, rfl, fun p => ?_, ?_, ?_, ?_⟩
  · rw [addWs_getD, G.ix, hT, List.filter_append]
    congr 1
    exact List.filter_congr fun i hi => (hwr i hi p).symm
  · unfold storePos
    rw [hT, List.zipIdx_append, List.foldl_append, G.spos, G.nS]
    unfold storePos
    simp
  · unfold mainPos
    rw [hX, List.zipIdx_append, List.foldl_append, G.mpos, G.nM]
    unfold mainPos
    simp
  · rw [G.fl, hX, List.foldl_append]
    show List.foldl (linStep t) _ X = _
    congr 1
    exact foldl_congr_mem _ fun b i hi => by simp only [linStep, hdeps i hi]

end Mochi.Impl.Agent
