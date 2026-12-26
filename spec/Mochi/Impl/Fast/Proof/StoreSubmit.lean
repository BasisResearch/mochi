import Mochi.Impl.Fast.Proof.StoreLines

/-!
# What `FState.submit` computes

The folds inside `submit`, in closed form: the tree ops with their pasts
(`tops_fold`), the line op ids per key and the registered compact ops
(`keys_fold`), and the ancestor set (`mem_addChange`).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

/-! ## Ancestors -/

theorem mem_foldl_insert (t : NSet) : ∀ (l : List Nat) (x : Nat),
    x ∈ l.foldl (fun s y => s.insert y) t ↔ x = x ∧ (x ∈ t ∨ x ∈ l)
  | [], x => by simp
  | y :: l, x => by
    rw [List.foldl_cons, mem_foldl_insert _ l x, Std.TreeSet.mem_insert]
    simp only [Nat.compare_eq_eq, List.mem_cons, true_and]
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inl h.symm)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h.symm)
      · exact .inr h

theorem mem_ancFold (A : Std.HashMap Nat NSet) : ∀ (deps : List Nat) (t : NSet) (a : Nat),
    a ∈ deps.foldl (fun s d => ((A.getD d {}).foldl (fun s x => s.insert x) s).insert d) t ↔
      a ∈ t ∨ ∃ d ∈ deps, a = d ∨ a ∈ A.getD d {}
  | [], t, a => by simp
  | d :: deps, t, a => by
    rw [List.foldl_cons, mem_ancFold A deps _ a, Std.TreeSet.mem_insert, Std.TreeSet.foldl_eq_foldl_toList,
      mem_foldl_insert]
    simp only [Nat.compare_eq_eq, Std.TreeSet.mem_toList, true_and, List.mem_cons]
    constructor
    · rintro ((h | h | h) | ⟨d', hd', h⟩)
      · exact .inr ⟨d, .inl rfl, .inl h.symm⟩
      · exact .inl h
      · exact .inr ⟨d, .inl rfl, .inr h⟩
      · exact .inr ⟨d', .inr hd', h⟩
    · rintro (h | ⟨d', hd' | hd', h⟩)
      · exact .inl (.inr (.inl h))
      · subst hd'
        rcases h with h | h
        · exact .inl (.inl h.symm)
        · exact .inl (.inr (.inr h))
      · exact .inr ⟨d', hd', h⟩

theorem addChange_anc (E : Env) (c : Nat) (deps : List Nat) (x : Nat) :
    (E.addChange c deps).anc.getD x {} = if c = x then E.ancOf deps else E.anc.getD x {} := by
  simp only [Env.addChange, Std.HashMap.getD_insert, beq_iff_eq]

theorem mem_ancOf (E : Env) (deps : List Nat) (a : Nat) :
    a ∈ E.ancOf deps ↔ ∃ d ∈ deps, a = d ∨ a ∈ E.anc.getD d {} := by
  unfold Env.ancOf
  split
  · rename_i d
    rw [Std.TreeSet.mem_insert]
    simp only [List.mem_singleton, exists_eq_left, Nat.compare_eq_eq]
    constructor
    · rintro (h | h)
      · exact .inl h.symm
      · exact .inr h
    · rintro (h | h)
      · exact .inl h.symm
      · exact .inr h
  · rw [mem_ancFold]
    simp

theorem mem_addChange (E : Env) (c : Nat) (deps : List Nat) (a : Nat) :
    a ∈ (E.addChange c deps).anc.getD c {} ↔ ∃ d ∈ deps, a = d ∨ a ∈ E.anc.getD d {} := by
  rw [addChange_anc, if_pos rfl, mem_ancOf]

/-! ## Registering line ops -/

theorem addOps_fold (c : Nat) : ∀ (ops : List (Nat × Lines.Raw)) (m : Std.HashMap Nat COp) (n : Nat),
    (ops.map (·.1)).Nodup →
    (∀ k (h : k < ops.length), (ops.foldl (fun (m, i) (id, raw) =>
        (m.insert id (⟨id, raw, c, i⟩ : COp), i + 1)) (m, n)).1[ops[k].1]? =
      some ⟨ops[k].1, ops[k].2, c, n + k⟩) ∧
    (∀ i, i ∉ ops.map (·.1) → (ops.foldl (fun (m, i) (id, raw) =>
        (m.insert id (⟨id, raw, c, i⟩ : COp), i + 1)) (m, n)).1[i]? = m[i]?)
  | [], m, n, _ => ⟨fun k h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | (id, raw) :: ops, m, n, hn => by
    simp only [List.foldl_cons]
    have hn' := (List.nodup_cons.1 hn)
    obtain ⟨h1, h2⟩ := addOps_fold c ops (m.insert id ⟨id, raw, c, n⟩) (n + 1) hn'.2
    refine ⟨fun k hk => ?_, fun i hi => ?_⟩
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [h2 id hn'.1, Std.HashMap.getElem?_insert_self]
        rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [h1 k (by simpa using hk)]
        simp [Nat.add_assoc, Nat.add_comm 1 k]
    · simp only [List.map_cons, List.mem_cons, not_or] at hi
      rw [h2 i hi.2, Std.HashMap.getElem?_insert]
      simp [Ne.symm hi.1]

theorem addOps_other (c : Nat) : ∀ (ops : List (Nat × Lines.Raw)) (m : Std.HashMap Nat COp) (n : Nat)
    (i : Nat), i ∉ ops.map (·.1) → (ops.foldl (fun (m, i) (id, raw) =>
        (m.insert id (⟨id, raw, c, i⟩ : COp), i + 1)) (m, n)).1[i]? = m[i]?
  | [], _, _, _, _ => rfl
  | (id, raw) :: ops, m, n, i, hi => by
    simp only [List.foldl_cons]
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [addOps_other c ops _ _ i hi.2, Std.HashMap.getElem?_insert]
    simp [Ne.symm hi.1]

/-- The line ops of a compact change at a key, as `submit` collects them. -/
def lopsOf (o : CObj) (p : Path) : List (Nat × Lines.Raw) :=
  o.edits.filterMap fun ed => match ed with
    | .line k ks i r => if k :: ks == p then some (i, r) else none
    | .tree .. => none

theorem filterMap_eq_map_filter {α β} (f : α → Option β) (q : α → Bool) (g : α → β)
    (h : ∀ x, f x = if q x then some (g x) else none) :
    ∀ l : List α, l.filterMap f = (l.filter q).map g
  | [] => rfl
  | x :: l => by
    rw [List.filterMap_cons, List.filter_cons, h x]
    by_cases hq : q x = true
    · simp [hq, filterMap_eq_map_filter f q g h l]
    · simp [hq, filterMap_eq_map_filter f q g h l]

theorem lopsOf_eq (o : CObj) (k : String) (ks : List String) :
    lopsOf o (k :: ks) = (atKey o.edits (k :: ks)).map fun e => (e.id, e.lraw) := by
  unfold lopsOf atKey
  apply filterMap_eq_map_filter
  intro e
  cases e with
  | tree i r => simp
  | line k' ks' i r => simp

theorem addOps_ops (E : Env) (c : Nat) (ops : List (Nat × Lines.Raw)) :
    (E.addOps c ops).1.ops = (ops.foldl (fun (m, i) (id, raw) =>
        (m.insert id (⟨id, raw, c, i⟩ : COp), i + 1)) (E.ops, 0)).1 := rfl

theorem addOps_anc (E : Env) (c : Nat) (ops : List (Nat × Lines.Raw)) :
    (E.addOps c ops).1.anc = E.anc := rfl

theorem addOps_ids (E : Env) (c : Nat) (ops : List (Nat × Lines.Raw)) :
    (E.addOps c ops).2 = ops.map (·.1) := rfl

/-! ## The folds of `submit` -/

/-- `submit`'s tree fold, with the ids accumulating NEWEST FIRST so that `anc` is the
shared tail of every past rather than a prefix copied per op. The ops it produces are
`treeExp`'s, as before; only the order inside each past has changed. -/
theorem tops_fold (anc : List Nat) : ∀ (es : List CEdit) (acc : Array Tree.Op × List Nat),
    List.foldl (fun acc ed => match ed with
      | CEdit.tree i r => (acc.fst.push { id := i, raw := r, past := acc.snd ++ anc }, i :: acc.snd)
      | CEdit.line _ _ _ _ => acc) acc es =
    (acc.1 ++ (treeExp (acc.2 ++ anc) (atKey es [])).toArray,
      ((atKey es []).map (·.id)).reverse ++ acc.2)
  | [], acc => by simp [treeExp, atKey_nil]
  | e :: es, acc => by
    rw [List.foldl_cons, tops_fold anc es]
    cases e with
    | tree i r =>
      rw [atKey_cons_eq (p := []) rfl]
      simp [treeExp, List.cons_append, List.append_assoc]
    | line k ks i r =>
      rw [atKey_cons_ne (p := []) (by simp)]

theorem keys_fold (o : CObj) : ∀ (ks : List Path) (acc : Env × List (Path × List Nat)),
    let R := List.foldl (fun x p =>
      ((x.fst.addOps o.id (lopsOf o p)).fst, x.snd ++ [(p, (x.fst.addOps o.id (lopsOf o p)).snd)])) acc ks
    R.2 = acc.2 ++ ks.map (fun p => (p, (lopsOf o p).map (·.1))) ∧ R.1.anc = acc.1.anc ∧
    (∀ i, i ∉ ks.flatMap (fun p => (lopsOf o p).map (·.1)) → R.1.ops[i]? = acc.1.ops[i]?) ∧
    ((ks.flatMap (fun p => (lopsOf o p).map (·.1))).Nodup → ∀ p ∈ ks, ∀ k (h : k < (lopsOf o p).length),
      R.1.ops[((lopsOf o p)[k]).1]? = some ⟨((lopsOf o p)[k]).1, ((lopsOf o p)[k]).2, o.id, k⟩)
  | [], acc => ⟨by simp, rfl, fun _ _ => rfl, fun _ _ hp => absurd hp List.not_mem_nil⟩
  | p :: ks, acc => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ := keys_fold o ks
      ((acc.fst.addOps o.id (lopsOf o p)).fst, acc.snd ++ [(p, (acc.fst.addOps o.id (lopsOf o p)).snd)])
    refine ⟨?_, ?_, fun i hi => ?_, fun hn q hq k hk => ?_⟩
    · rw [h1]; simp [addOps_ids]
    · rw [h2]; rfl
    · simp only [List.flatMap_cons, List.mem_append, not_or] at hi
      rw [h3 i hi.2, addOps_ops]
      exact addOps_other o.id _ _ _ i hi.1
    · rw [List.flatMap_cons] at hn
      have hn1 := (List.nodup_append.1 hn).1
      have hn2 := (List.nodup_append.1 hn).2.1
      have hdis := (List.nodup_append.1 hn).2.2
      by_cases hq' : q ∈ ks
      · exact h4 hn2 q hq' k hk
      · have hqp : q = p := by
          rcases List.mem_cons.1 hq with h | h
          · exact h
          · exact absurd h hq'
        subst hqp
        have hmem : ((lopsOf o q)[k]).1 ∈ (lopsOf o q).map (·.1) :=
          List.mem_map_of_mem (List.getElem_mem hk)
        rw [h3 _ (fun hm => hdis _ hmem _ hm rfl), addOps_ops]
        have := (addOps_fold o.id (lopsOf o q) acc.1.ops 0 hn1).1 k hk
        rw [this, Nat.zero_add]

/-- The line keys of a compact change, in order of first appearance. -/
def keysOf (o : CObj) : List Path :=
  (o.edits.filterMap fun ed => match ed with
    | .line k ks _ _ => some (k :: ks)
    | .tree .. => none).eraseDups

/-- The past of a submitted change's first tree op. -/
def ancTreeOf (st : FState) (o : CObj) : List Nat :=
  sortIds (((st.env.addChange o.id o.deps).anc.getD o.id {}).toList.flatMap (st.treeIds.getD · []))

/-- `submit`'s ancestor tree ids: only computed for a change with tree ops. -/
def ancTreeLazy (st : FState) (o : CObj) : List Nat :=
  if o.edits.any (fun e => match e with | .tree .. => true | .line .. => false) then ancTreeOf st o else []

theorem atKey_nil_of_noTree {o : CObj}
    (h : (o.edits.any fun e => match e with | .tree .. => true | .line .. => false) = false) :
    atKey o.edits [] = [] := by
  unfold atKey
  apply List.filter_eq_nil_iff.2
  intro e he
  have := List.any_eq_false.1 h e he
  cases e <;> simp_all [CEdit.key]

theorem treeExp_lazy (st : FState) (o : CObj) :
    treeExp ([] ++ ancTreeLazy st o) (atKey o.edits []) = treeExp (ancTreeOf st o) (atKey o.edits []) := by
  unfold ancTreeLazy
  split
  · simp
  · next h => rw [atKey_nil_of_noTree (by simpa using h)]; rfl

def lineIdsOf (o : CObj) : List Nat := (keysOf o).flatMap fun p => (lopsOf o p).map (·.1)

structure SubmitFacts (st st' : FState) (o : CObj) : Prop where
  fresh : st.changes.contains o.id = false
  changes : st'.changes = st.changes.insert o.id o
  treeIds : st'.treeIds = st.treeIds.insert o.id ((atKey o.edits []).map (·.id))
  treeOps : st'.treeOps = st.treeOps.insert o.id (treeExp (ancTreeOf st o) (atKey o.edits [])).toArray
  lineOps : st'.lineOps = st.lineOps.insert o.id ((keysOf o).map fun p => (p, (lopsOf o p).map (·.1)))
  anc : st'.env.anc = (st.env.addChange o.id o.deps).anc
  opsOld : ∀ i, i ∉ lineIdsOf o → st'.env.ops[i]? = st.env.ops[i]?
  opsNew : (lineIdsOf o).Nodup → ∀ p ∈ keysOf o, ∀ k (h : k < (lopsOf o p).length),
    st'.env.ops[((lopsOf o p)[k]).1]? = some ⟨((lopsOf o p)[k]).1, ((lopsOf o p)[k]).2, o.id, k⟩
  storeOrder : st'.storeOrder = st.storeOrder.push o.id
  main : st'.main = st.main
  mainSet : st'.mainSet = st.mainSet
  snaps : st'.snaps = st.snaps
  head : st'.head = st.head
  headIs : st'.headIs = st.headIs
  texts : st'.texts = o.texts.foldr (fun (i, b) m => m.insert i b) st.texts
  nextId : st'.nextId = (FState.idsOf o).foldl max (st.nextId - 1) + 1
  nextChange : st'.nextChange = max st.nextChange (o.id + 1)

theorem submit_facts {st st' : FState} {o : CObj} (h : st.submit o = some st') : SubmitFacts st st' o := by
  unfold FState.submit at h
  split at h
  · cases h
  · next hc =>
    simp only at h
    cases h
    have hk := keys_fold o (keysOf o) (st.env.addChange o.id o.deps, [])
    have ht := tops_fold (ancTreeLazy st o) o.edits (#[], [])
    exact {
      fresh := by simpa using hc
      changes := rfl
      -- The fold now accumulates newest first and `submit` turns it back, so `treeIds` is
      -- the same ascending list it always was.
      treeIds := congrArg (st.treeIds.insert o.id)
        ((congrArg (fun x => x.snd.reverse) ht).trans (by simp))
      treeOps := congrArg (st.treeOps.insert o.id) ((congrArg Prod.fst ht).trans
        (by rw [treeExp_lazy]; simp))
      lineOps := congrArg (st.lineOps.insert o.id) (hk.1.trans (by simp))
      anc := hk.2.1
      opsOld := hk.2.2.1
      opsNew := hk.2.2.2
      storeOrder := rfl
      main := rfl
      mainSet := rfl
      snaps := rfl
      head := rfl
      headIs := rfl
      texts := rfl
      nextId := rfl
      nextChange := rfl }

end Mochi.Impl.Fast
