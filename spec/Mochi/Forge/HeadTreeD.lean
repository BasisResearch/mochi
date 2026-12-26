import Mochi.Forge.HeadTree
import Mochi.Forge.HeadDisk
import Mochi.Impl.Fast.Proof.StoreSimLand
import Mochi.Forge.Repo

/-!
# C16-R-disk S2: the head tree from its writers

The head tree is its writers' tree ops on main applied in landing order
(`Disk.headFold` at the tree key). Built the same way with every op's past
replaced by a short list `R` (the earlier ops on its inode), it is the head's
list with each past cut (`treeFoldD_eq`), which flattens to the same tree
(`HeadTree.flatten_map`) when `R` answers happens-before on one inode as the
pasts do.
-/

namespace Mochi.Forge.HeadTree

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent

/-- An op with its past replaced by `R`'s list for its id. -/
def cut (R : Std.HashMap Nat (List Nat)) (o : Tree.Op) : Tree.Op := ⟨o.id, o.raw, R.getD o.id []⟩

/-- The tree fold's step. -/
def tstepT (s : Array Tree.Op × Std.HashSet Nat) (x : Tree.Op) : Array Tree.Op × Std.HashSet Nat :=
  if s.2.contains x.id then s else (s.1.push x, s.2.insert x.id)

theorem applyTree_tree (l ops : Array Tree.Op) (has : Std.HashSet Nat) :
    FRC.applyTree l (.tree ops has) = .tree (l.toList.foldl tstepT (ops, has)).1 (l.toList.foldl tstepT (ops, has)).2 := by
  unfold FRC.applyTree; simp only; rw [← Array.foldl_toList]; rfl

theorem fold_cut (R : Std.HashMap Nat (List Nat)) : ∀ (L : List Tree.Op) (ops : Array Tree.Op) (has : Std.HashSet Nat),
    (L.map (cut R)).foldl tstepT (ops.map (cut R), has) =
      (((L.foldl tstepT (ops, has)).1).map (cut R), (L.foldl tstepT (ops, has)).2)
  | [], _, _ => rfl
  | x :: L, ops, has => by
    simp only [List.map_cons, List.foldl_cons]
    unfold tstepT
    simp only [show (cut R x).id = x.id from rfl]
    split
    · exact fold_cut R L ops has
    · rw [← Array.map_push]; exact fold_cut R L (ops.push x) (has.insert x.id)

theorem applyTree_cut (R : Std.HashMap Nat (List Nat)) (l ops : Array Tree.Op) (has : Std.HashSet Nat) :
    FRC.applyTree (l.map (cut R)) (.tree (ops.map (cut R)) has) =
      .tree ((FRC.applyTree l (.tree ops has)).treeOps.map (cut R)) (l.toList.foldl tstepT (ops, has)).2 := by
  rw [applyTree_tree, applyTree_tree, Array.toList_map, fold_cut]; rfl

/-- The tree from writers `W`, each with its ops. -/
def treeFold (opsOf : ChangeId → Array Tree.Op) (W : List ChangeId) : FRC :=
  W.foldl (fun h c => FRC.applyTree (opsOf c) h) (.tree #[] {})

theorem treeFold_go (R : Std.HashMap Nat (List Nat)) (opsOf opsD : ChangeId → Array Tree.Op) :
    ∀ (W : List ChangeId), (∀ c ∈ W, opsD c = (opsOf c).map (cut R)) →
    ∀ (ops : Array Tree.Op) (has : Std.HashSet Nat),
      ∃ has', W.foldl (fun h c => FRC.applyTree (opsD c) h) (.tree (ops.map (cut R)) has) =
        .tree ((W.foldl (fun h c => FRC.applyTree (opsOf c) h) (.tree ops has)).treeOps.map (cut R)) has' ∧
        (W.foldl (fun h c => FRC.applyTree (opsOf c) h) (.tree ops has)) =
          .tree (W.foldl (fun h c => FRC.applyTree (opsOf c) h) (.tree ops has)).treeOps has'
  | [], _, ops, has => ⟨has, rfl, rfl⟩
  | c :: W, hW, ops, has => by
    simp only [List.foldl_cons]
    rw [hW c (List.mem_cons_self ..), applyTree_cut, applyTree_tree (opsOf c)]
    exact treeFold_go R opsOf opsD W (fun d hd => hW d (List.mem_cons_of_mem _ hd)) _ _

/-- **Cutting each writer's pasts cuts the tree's.** -/
theorem treeFold_cut (R : Std.HashMap Nat (List Nat)) (opsOf opsD : ChangeId → Array Tree.Op)
    (W : List ChangeId) (hW : ∀ c ∈ W, opsD c = (opsOf c).map (cut R)) :
    (treeFold opsD W).treeOps.toList = (treeFold opsOf W).treeOps.toList.map (cut R) := by
  obtain ⟨has', h1, -⟩ := treeFold_go R opsOf opsD W hW #[] {}
  unfold treeFold
  rw [show (#[] : Array Tree.Op) = (#[] : Array Tree.Op).map (cut R) by simp, h1]
  simp [FRC.treeOps]

/-- The head at the tree key folds its writers' tree ops. -/
theorem headFold_tree (st : FState) :
    Mochi.Disk.headFold st [] =
      treeFold (fun c => st.treeOps.getD c #[]) (st.main.toList.filter fun i => decide ([] ∈ st.writesOf i)) := by
  unfold Mochi.Disk.headFold treeFold
  rw [← Array.foldl_toList]
  generalize st.main.toList = M
  have : ∀ (M : List ChangeId) (h : FRC),
      M.foldl (fun h i => if [] ∈ st.writesOf i then st.applyOwn i [] h else h) h =
        (M.filter fun i => decide ([] ∈ st.writesOf i)).foldl (fun h c => FRC.applyTree (st.treeOps.getD c #[]) h) h := by
    intro M
    induction M with
    | nil => intro h; rfl
    | cons i M ih =>
      intro h
      simp only [List.foldl_cons, List.filter_cons]
      by_cases hi : [] ∈ st.writesOf i
      · simp only [hi, ↓reduceIte, decide_true, List.foldl_cons]; rw [ih]; rfl
      · simp only [hi, ↓reduceIte, decide_false, Bool.false_eq_true]; rw [ih]
  rw [this]; rfl

/-! ## The cut pasts, from the writers -/

/-- A tree edit's position: its id, change, index among the change's tree edits, edit. -/
abbrev TEnt := Nat × ChangeId × Nat × CEdit

def tidx (c : ChangeId) : Nat → List CEdit → List TEnt
  | _, [] => []
  | n, e :: es => (e.id, c, n, e) :: tidx c (n + 1) es

theorem mem_tidx (c : ChangeId) : ∀ (n : Nat) (es : List CEdit) (t : TEnt), t ∈ tidx c n es ↔
    ∃ j, ∃ h : j < es.length, t = (es[j].id, c, n + j, es[j])
  | _, [], t => by simp [tidx]
  | n, e :: es, t => by
    simp only [tidx, List.mem_cons, mem_tidx c (n + 1) es t]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨j + 1, by simp; omega, by simp; omega⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; simp
      | succ j => right; exact ⟨j, by simp at hj; omega, by simp; omega⟩

/-- The tree edits of writers `W`. -/
def tentsOf (get : ChangeId → Option CObj) (W : List ChangeId) : List TEnt :=
  W.flatMap fun c => match get c with
    | some o => tidx c 0 (atKey o.edits [])
    | none => []

/-- The inode an edit acts on. -/
def ino (e : CEdit) : Tree.Inode := Tree.Op.inode ⟨e.id, e.traw, []⟩

theorem inode_ino (e : CEdit) (p : List Nat) : (⟨e.id, e.traw, p⟩ : Tree.Op).inode = ino e := rfl

/-- Group entries by inode. -/
def groupIno (ts : List TEnt) : Std.HashMap Tree.Inode (List TEnt) :=
  ts.foldl (fun m t => m.insert (ino t.2.2.2) (t :: m.getD (ino t.2.2.2) [])) {}

theorem groupIno_go : ∀ (ts : List TEnt) (m : Std.HashMap Tree.Inode (List TEnt)) (i : Tree.Inode) (t : TEnt),
    t ∈ (ts.foldl (fun m t => m.insert (ino t.2.2.2) (t :: m.getD (ino t.2.2.2) [])) m).getD i [] ↔
      t ∈ m.getD i [] ∨ (t ∈ ts ∧ ino t.2.2.2 = i)
  | [], m, i, t => by simp
  | u :: ts, m, i, t => by
    simp only [List.foldl_cons]
    rw [groupIno_go ts _ i t, Std.HashMap.getD_insert]
    by_cases h : ino u.2.2.2 = i
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((rfl | h) | ⟨h1, h2⟩)
        · exact .inr ⟨.inl rfl, rfl⟩
        · exact .inl h
        · exact .inr ⟨.inr h1, h2⟩
      · rintro (h | ⟨rfl | h1, h2⟩)
        · exact .inl (.inr h)
        · exact .inl (.inl rfl)
        · exact .inr ⟨h1, h2⟩
    · have hb : (ino u.2.2.2 == i) = false := by simpa using h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact .inl h1
        · exact .inr ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact .inl h1
        · rcases List.mem_cons.1 h1 with h1 | h1
          · subst h1; exact absurd h2 h
          · exact .inr ⟨h1, h2⟩

theorem mem_groupIno (ts : List TEnt) (i : Tree.Inode) (t : TEnt) :
    t ∈ (groupIno ts).getD i [] ↔ t ∈ ts ∧ ino t.2.2.2 = i := by
  unfold groupIno; rw [groupIno_go]; simp

/-- Whether entry `t` is before the `j`-th tree edit of `c`. -/
def before (past : ChangeId → Std.HashSet ChangeId) (c : ChangeId) (j : Nat) (t : TEnt) : Bool :=
  (past c).contains t.2.1 || (t.2.1 == c && decide (t.2.2.1 < j))

/-- The cut past of entry `t`: the ids before it on its inode. -/
def cutPast (past : ChangeId → Std.HashSet ChangeId) (G : Std.HashMap Tree.Inode (List TEnt)) (t : TEnt) : List Nat :=
  ((G.getD (ino t.2.2.2) []).filter (before past t.2.1 t.2.2.1)).map (·.1)

/-- The cut pasts of every tree edit of `W`, by id. -/
def cutMap (get : ChangeId → Option CObj) (past : ChangeId → Std.HashSet ChangeId) (W : List ChangeId) :
    Std.HashMap Nat (List Nat) :=
  let ts := tentsOf get W
  let G := groupIno ts
  ts.foldl (fun m t => m.insert t.1 (cutPast past G t)) {}

/-- Inserting entries each `f`'s, every key inserted holds `f`'s value. -/
theorem insF_get {β : Type} (f : Nat → Option β) : ∀ (l : List (Nat × β)) (m : Std.HashMap Nat β),
    (∀ e ∈ l, f e.1 = some e.2) → (∀ x, m[x]? = none ∨ m[x]? = f x) →
    ∀ x, ((l.foldl (fun m e => m.insert e.1 e.2) m)[x]? = none ∨ (l.foldl (fun m e => m.insert e.1 e.2) m)[x]? = f x) ∧
      ((m[x]?.isSome ∨ x ∈ l.map (·.1)) → ((l.foldl (fun m e => m.insert e.1 e.2) m)[x]?).isSome)
  | [], m, _, hm, x => ⟨hm x, fun h => by
      rcases h with h | h
      · exact h
      · simp at h⟩
  | e :: l, m, hl, hm, x => by
    have hm' : ∀ y, (m.insert e.1 e.2)[y]? = none ∨ (m.insert e.1 e.2)[y]? = f y := by
      intro y
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i h; right; rw [← hl e (List.mem_cons_self ..)]; simp at h; rw [h]
      · exact hm y
    have ih := insF_get f l (m.insert e.1 e.2) (fun e' he => hl e' (List.mem_cons_of_mem _ he)) hm' x
    refine ⟨ih.1, fun h => ih.2 ?_⟩
    rw [List.map_cons, List.mem_cons] at h
    rcases h with h | h | h
    · left; rw [Std.HashMap.getElem?_insert]; split <;> simp_all
    · left; rw [Std.HashMap.getElem?_insert]; simp [h]
    · right; exact h

theorem insF_mem {β : Type} (f : Nat → Option β) {l : List (Nat × β)} (hl : ∀ e ∈ l, f e.1 = some e.2)
    {x : Nat} (hx : x ∈ l.map (·.1)) :
    (l.foldl (fun (m : Std.HashMap Nat β) e => m.insert e.1 e.2) {})[x]? = f x := by
  obtain ⟨h1, h2⟩ := insF_get f l {} hl (fun _ => .inl (by simp)) x
  rcases h1 with h | h
  · have := h2 (.inr hx); rw [h] at this; cases this
  · exact h

theorem fold_mem : ∀ (L : List Tree.Op) (ops : Array Tree.Op) (has : Std.HashSet Nat) (x : Tree.Op),
    x ∈ (L.foldl tstepT (ops, has)).1.toList → x ∈ ops.toList ∨ x ∈ L
  | [], _, _, x, h => .inl h
  | y :: L, ops, has, x, h => by
    simp only [List.foldl_cons] at h
    unfold tstepT at h
    split at h
    · rcases fold_mem L ops has x h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases fold_mem L (ops.push y) (has.insert y.id) x h with h | h
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact .inl h
        · exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ h)

theorem treeFold_mem (opsOf : ChangeId → Array Tree.Op) : ∀ (W : List ChangeId) (ops : Array Tree.Op)
    (has : Std.HashSet Nat) (x : Tree.Op),
    x ∈ (W.foldl (fun h c => FRC.applyTree (opsOf c) h) (.tree ops has)).treeOps.toList →
      x ∈ ops.toList ∨ ∃ c ∈ W, x ∈ (opsOf c).toList
  | [], _, _, x, h => .inl h
  | c :: W, ops, has, x, h => by
    simp only [List.foldl_cons] at h
    rw [applyTree_tree] at h
    rcases treeFold_mem opsOf W _ _ x h with h | ⟨d, hd, hx⟩
    · rcases fold_mem _ ops has x h with h | h
      · exact .inl h
      · exact .inr ⟨c, List.mem_cons_self .., h⟩
    · exact .inr ⟨d, List.mem_cons_of_mem _ hd, hx⟩

/-- A writer's tree ops at the head, each past cut. -/
def opsD (get : ChangeId → Option CObj) (R : Std.HashMap Nat (List Nat)) (c : ChangeId) : Array Tree.Op :=
  match get c with
  | some o => ((atKey o.edits []).map fun e => (⟨e.id, e.traw, R.getD e.id []⟩ : Tree.Op)).toArray
  | none => #[]

/-- **The head tree from its writers `W`**, with pasts cut to one inode. -/
def treeD (get : ChangeId → Option CObj) (past : ChangeId → Std.HashSet ChangeId) (W : List ChangeId) :
    List Tree.Op :=
  (treeFold (opsD get (cutMap get past W)) W).treeOps.toList

theorem treeExp_cut (R : Std.HashMap Nat (List Nat)) : ∀ (pre : List Nat) (es : List CEdit),
    (treeExp pre es).map (cut R) = es.map fun e => (⟨e.id, e.traw, R.getD e.id []⟩ : Tree.Op)
  | _, [] => rfl
  | pre, e :: es => by simp only [treeExp, List.map_cons, treeExp_cut R _ es]; rfl

section
variable {st : FState} (I : st.Inv)
include I

omit I in
/-- A tree entry of the writers is the `j`-th tree edit of a stored change in `W`. -/
theorem tent_ok {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?) {W : List ChangeId}
    {t : TEnt} (ht : t ∈ tentsOf get W) :
    t.2.1 ∈ W ∧ ∃ o, st.changes[t.2.1]? = some o ∧ ∃ h : t.2.2.1 < (atKey o.edits []).length,
      t = ((atKey o.edits [])[t.2.2.1].id, t.2.1, t.2.2.1, (atKey o.edits [])[t.2.2.1]) := by
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 ht
  rw [hg c] at he
  cases ho : st.changes[c]? with
  | none => rw [ho] at he; cases he
  | some o =>
    rw [ho] at he
    obtain ⟨j, hj, rfl⟩ := (mem_tidx c 0 _ t).1 he
    simp only [Nat.zero_add]
    exact ⟨hc, o, ho, hj, rfl⟩

omit I in
theorem tent_mem {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?) {W : List ChangeId}
    {c : ChangeId} (hc : c ∈ W) {o : CObj} (ho : st.changes[c]? = some o) {j : Nat}
    (hj : j < (atKey o.edits []).length) :
    ((atKey o.edits [])[j].id, c, j, (atKey o.edits [])[j]) ∈ tentsOf get W :=
  List.mem_flatMap.2 ⟨c, hc, by rw [hg c, ho]; exact (mem_tidx c 0 _ _).2 ⟨j, hj, by simp⟩⟩

theorem idx_uniq {c : ChangeId} {o : CObj} (ho : st.changes[c]? = some o) {i j : Nat}
    (hi : i < (atKey o.edits []).length) (hj : j < (atKey o.edits []).length)
    (e : (atKey o.edits [])[i].id = (atKey o.edits [])[j].id) : i = j := by
  have hn := atKey_nodup (I.edits_nodup ho) []
  have := (List.Nodup.getElem_inj hn (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).1
  exact this (by simpa using e)

/-- **Two tree entries with one id are one entry.** -/
theorem tents_uniq {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?) {W : List ChangeId}
    {t t' : TEnt} (ht : t ∈ tentsOf get W) (ht' : t' ∈ tentsOf get W) (e : t.1 = t'.1) : t = t' := by
  obtain ⟨-, o, ho, hj, htt⟩ := tent_ok hg ht
  obtain ⟨-, o', ho', hj', htt'⟩ := tent_ok hg ht'
  have e' : (atKey o.edits [])[t.2.2.1].id = (atKey o'.edits [])[t'.2.2.1].id := by
    rw [htt, htt'] at e; exact e
  obtain ⟨hcc, hee⟩ := I.uniq ho ho' (atKey_sub (List.getElem_mem hj)).1 (atKey_sub (List.getElem_mem hj')).1 e'
  have hoo : o = o' := by rw [hcc] at ho; rw [ho] at ho'; exact Option.some.inj ho'
  subst hoo
  have hjj := idx_uniq I ho hj hj' (by rw [hee])
  rw [htt, htt']
  simp only [hcc, hjj]

/-- **The cut past of each tree edit, by id.** -/
theorem cutMap_get {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    (past : ChangeId → Std.HashSet ChangeId) {W : List ChangeId} {t : TEnt} (ht : t ∈ tentsOf get W) :
    (cutMap get past W).getD t.1 [] = cutPast past (groupIno (tentsOf get W)) t := by
  unfold cutMap
  simp only
  have hfm : ((tentsOf get W).foldl (fun m t => m.insert t.1 (cutPast past (groupIno (tentsOf get W)) t))
      ({} : Std.HashMap Nat (List Nat))) =
      (((tentsOf get W).map fun t => (t.1, cutPast past (groupIno (tentsOf get W)) t)).foldl
        (fun (m : Std.HashMap Nat (List Nat)) e => m.insert e.1 e.2) {}) := by
    rw [List.foldl_map]
  rw [hfm, Std.HashMap.getD_eq_getD_getElem?]
  let f : Nat → Option (List Nat) := fun x =>
    ((tentsOf get W).find? (·.1 == x)).map (cutPast past (groupIno (tentsOf get W)))
  have hf : ∀ u ∈ tentsOf get W, f u.1 = some (cutPast past (groupIno (tentsOf get W)) u) := by
    intro u hu
    show Option.map _ _ = _
    cases hfd : (tentsOf get W).find? (·.1 == u.1) with
    | none =>
      have := List.find?_eq_none.1 hfd u hu
      simp at this
    | some u' =>
      have hu' := List.mem_of_find?_eq_some hfd
      have he := List.find?_some hfd
      simp only [beq_iff_eq] at he
      rw [tents_uniq I hg hu' hu he]; rfl
  rw [insF_mem f (fun e he => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he; exact hf u hu)
    (List.mem_map.2 ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, rfl⟩), hf t ht]
  rfl

/-- A head tree op of a stored change is its `j`-th tree edit with its full past. -/
theorem treeOp_shape {c : ChangeId} {o : CObj} (ho : st.changes[c]? = some o) {x : Tree.Op}
    (hx : x ∈ (st.treeOps.getD c #[]).toList) :
    ∃ j, ∃ h : j < (atKey o.edits []).length, x = ⟨(atKey o.edits [])[j].id, (atKey o.edits [])[j].traw,
      (((atKey o.edits []).take j).map (·.id)).reverse ++ st.base c []⟩ := by
  rw [I.treeOps c o ho] at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hj' : j < (atKey o.edits []).length := by rw [treeExp_length] at hj; exact hj
  exact ⟨j, hj', treeExp_get _ _ j hj'⟩

/-- An ancestor's tree op is in the base exactly when its change is an ancestor. -/
theorem base_iff (hk : ordOK st = true) {past : ChangeId → Std.HashSet ChangeId}
    (hp : ∀ a ∈ st.storeOrder.toList, (past a).contains = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    {c : ChangeId} (hcs : c ∈ st.storeOrder.toList) {ca : ChangeId} {oa : CObj} (hoa : st.changes[ca]? = some oa)
    {ja : Nat} (hja : ja < (atKey oa.edits []).length) :
    (atKey oa.edits [])[ja].id ∈ st.base c [] ↔ (past c).contains ca = true := by
  have hea : (atKey oa.edits [])[ja] ∈ oa.edits := (atKey_sub (List.getElem_mem hja)).1
  rw [hp c hcs, ← anc_iff I hk hcs]
  show _ ∈ sortIds _ ↔ _
  rw [mem_sortIds, List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, hx⟩
    have hd' : d ∈ st.env.anc.getD c {} := Std.TreeSet.mem_toList.1 hd
    obtain ⟨od, hod⟩ := FState.get_of_contains (I.ancReg c d hd')
    rw [I.treeIds d od hod] at hx
    obtain ⟨e, he, hid⟩ := List.mem_map.1 hx
    obtain ⟨hdc, -⟩ := I.uniq hod hoa (atKey_sub he).1 hea hid
    subst hdc
    exact Std.TreeSet.mem_iff_contains.1 hd'
  · intro h
    refine ⟨ca, Std.TreeSet.mem_toList.2 (Std.TreeSet.mem_iff_contains.2 h), ?_⟩
    rw [I.treeIds ca oa hoa]
    exact List.mem_map.2 ⟨_, List.getElem_mem hja, rfl⟩

/-- A tree op is among the earlier ones of change `c` exactly when it is `c`'s, earlier. -/
theorem take_iff {c : ChangeId} {o : CObj} (ho : st.changes[c]? = some o) {j : Nat}
    {ca : ChangeId} {oa : CObj} (hoa : st.changes[ca]? = some oa)
    {ja : Nat} (hja : ja < (atKey oa.edits []).length) :
    (atKey oa.edits [])[ja].id ∈ ((atKey o.edits []).take j).map (·.id) ↔ (ca = c ∧ ja < j) := by
  have hea : (atKey oa.edits [])[ja] ∈ oa.edits := (atKey_sub (List.getElem_mem hja)).1
  constructor
  · intro h
    obtain ⟨e, he, hid⟩ := List.mem_map.1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    have hi' : i < (atKey o.edits []).length := by simp at hi; omega
    have hij : i < j := by simp at hi; omega
    rw [List.getElem_take] at hid
    obtain ⟨hcc, hee⟩ := I.uniq ho hoa (atKey_sub (List.getElem_mem hi')).1 hea hid
    subst hcc
    have hoo : o = oa := by rw [ho] at hoa; exact Option.some.inj hoa
    subst hoo
    have := idx_uniq I ho hi' hja hid
    exact ⟨rfl, this ▸ hij⟩
  · rintro ⟨rfl, hlt⟩
    have hoo : o = oa := by rw [ho] at hoa; exact Option.some.inj hoa
    subst hoo
    refine List.mem_map.2 ⟨(atKey o.edits [])[ja], ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨ja, by simp; omega, by simp⟩

/-- **A cut past answers happens-before as the full past does**, for an op on the same inode. -/
theorem cut_contains (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {past : ChangeId → Std.HashSet ChangeId}
    (hp : ∀ a ∈ st.storeOrder.toList, (past a).contains = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    {W : List ChangeId}
    {c : ChangeId} {o : CObj} (ho : st.changes[c]? = some o) {j : Nat} (hj : j < (atKey o.edits []).length)
    {ca : ChangeId} (hcaW : ca ∈ W) {oa : CObj} (hoa : st.changes[ca]? = some oa) {ja : Nat}
    (hja : ja < (atKey oa.edits []).length)
    (hino : ino (atKey oa.edits [])[ja] = ino (atKey o.edits [])[j]) :
    (cutPast past (groupIno (tentsOf get W)) ((atKey o.edits [])[j].id, c, j, (atKey o.edits [])[j])).contains
        (atKey oa.edits [])[ja].id =
      ((((atKey o.edits []).take j).map (·.id)).reverse ++ st.base c []).contains (atKey oa.edits [])[ja].id := by
  have hcs : c ∈ st.storeOrder.toList := (I.ordMem c).2 (I.contains_of ho)
  have hta := tent_mem hg hcaW hoa hja
  apply Bool.eq_iff_iff.2
  -- `past` is newest first now, so put the two sides of the append back the way the rest
  -- of this proof reads them; membership does not care which way round they are.
  rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_append, List.mem_reverse, or_comm,
    base_iff I hk hp hcs hoa hja,
    take_iff I ho hoa hja]
  unfold cutPast
  simp only [List.mem_map, List.mem_filter, mem_groupIno]
  constructor
  · rintro ⟨t, ⟨⟨ht, -⟩, hb⟩, hid⟩
    have := tents_uniq I hg ht hta hid
    subst this
    simpa [before] using hb
  · intro h
    refine ⟨_, ⟨⟨hta, hino⟩, ?_⟩, rfl⟩
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact h

/-- **The head tree from its writers is the head's with each past cut.** -/
theorem treeD_eq {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    (past : ChangeId → Std.HashSet ChangeId)
    (HF : st.head.get [] = Mochi.Disk.headFold st [])
    {W : List ChangeId} (hW : W = st.main.toList.filter fun i => decide ([] ∈ st.writesOf i)) :
    treeD get past W = (st.head.get []).treeOps.toList.map (cut (cutMap get past W)) := by
  unfold treeD
  rw [HF, headFold_tree, ← hW]
  apply treeFold_cut
  intro c hc
  have hcm : c ∈ st.main.toList := by rw [hW] at hc; exact (List.mem_filter.1 hc).1
  obtain ⟨o, ho⟩ := FState.get_of_contains (I.mainReg c hcm)
  unfold opsD
  rw [hg c, ho]
  apply Array.ext'
  rw [Array.toList_map, I.treeOps c o ho, treeExp_cut]

/-- **The cut keeps happens-before on each inode.** -/
theorem keeps (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {past : ChangeId → Std.HashSet ChangeId}
    (hp : ∀ a ∈ st.storeOrder.toList, (past a).contains = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    (HF : st.head.get [] = Mochi.Disk.headFold st [])
    {W : List ChangeId} (hW : W = st.main.toList.filter fun i => decide ([] ∈ st.writesOf i)) :
    Keeps (st.head.get []).treeOps.toList (cut (cutMap get past W)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  have shape : ∀ x ∈ (st.head.get []).treeOps.toList, ∃ c ∈ W, ∃ o, st.changes[c]? = some o ∧
      ∃ j, ∃ h : j < (atKey o.edits []).length, x = ⟨(atKey o.edits [])[j].id, (atKey o.edits [])[j].traw,
        (((atKey o.edits []).take j).map (·.id)).reverse ++ st.base c []⟩ := by
    intro x hx
    rw [HF, headFold_tree, ← hW] at hx
    rcases treeFold_mem _ W #[] {} x hx with h | ⟨c, hc, hxc⟩
    · simp at h
    · have hcm : c ∈ st.main.toList := by rw [hW] at hc; exact (List.mem_filter.1 hc).1
      obtain ⟨o, ho⟩ := FState.get_of_contains (I.mainReg c hcm)
      exact ⟨c, hc, o, ho, treeOp_shape I ho hxc⟩
  intro a ha b hb hab
  obtain ⟨ca, hcaW, oa, hoa, ja, hja, rfl⟩ := shape a ha
  obtain ⟨c, hcW, o, ho, j, hj, rfl⟩ := shape b hb
  show ((cutMap get past W).getD _ []).contains _ = List.contains _ _
  rw [cutMap_get I hg past (tent_mem hg hcW ho hj)]
  exact cut_contains I hk hg hp ho hj hcaW hoa hja (by rw [← inode_ino, ← inode_ino]; exact hab)

/-- **The site's files, from the head tree's writers.** -/
theorem files_treeD (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {past : ChangeId → Std.HashSet ChangeId}
    (hp : ∀ a ∈ st.storeOrder.toList, (past a).contains = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    (HF : st.head.get [] = Mochi.Disk.headFold st [])
    {W : List ChangeId} (hW : W = st.main.toList.filter fun i => decide ([] ∈ st.writesOf i))
    (src : Mochi.Forge.Repo.Src) (hs : src.tree = (st.head.get []).treeOps.toList) :
    Mochi.Forge.Repo.files src = Mochi.Forge.Repo.files { src with tree := treeD get past W } := by
  unfold Mochi.Forge.Repo.files
  simp only
  rw [treeD_eq I hg past HF hW, flatten_map (keeps I hk hg hp HF hW), hs]
  simp only [liveFiles_map (g := cut (cutMap get past W)) (fun _ => rfl) (fun _ => rfl)]

end

/-! ## With each past as a function (`AncBits.pastBits`) -/

/-- Whether entry `t` is beforeB the `j`-th tree edit of `c`. -/
def beforeB (pb : ChangeId → ChangeId → Bool) (c : ChangeId) (j : Nat) (t : TEnt) : Bool :=
  pb c t.2.1 || (t.2.1 == c && decide (t.2.2.1 < j))

/-- The cut pb of entry `t`: the ids beforeB it on its inode. -/
def cutPastB (pb : ChangeId → ChangeId → Bool) (G : Std.HashMap Tree.Inode (List TEnt)) (t : TEnt) : List Nat :=
  ((G.getD (ino t.2.2.2) []).filter (beforeB pb t.2.1 t.2.2.1)).map (·.1)

/-- The cut pasts of every tree edit of `W`, by id. -/
def cutMapB (get : ChangeId → Option CObj) (pb : ChangeId → ChangeId → Bool) (W : List ChangeId) :
    Std.HashMap Nat (List Nat) :=
  let ts := tentsOf get W
  let G := groupIno ts
  ts.foldl (fun m t => m.insert t.1 (cutPastB pb G t)) {}

/-- **The head tree from its writers `W`**, with pasts cut to one inode. -/
def treeDB (get : ChangeId → Option CObj) (pb : ChangeId → ChangeId → Bool) (W : List ChangeId) :
    List Tree.Op :=
  (treeFold (opsD get (cutMapB get pb W)) W).treeOps.toList

section
variable {st : FState} (I : st.Inv)
include I

/-- **The cut pb of each tree edit, by id.** -/
theorem cutMapB_get {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    (pb : ChangeId → ChangeId → Bool) {W : List ChangeId} {t : TEnt} (ht : t ∈ tentsOf get W) :
    (cutMapB get pb W).getD t.1 [] = cutPastB pb (groupIno (tentsOf get W)) t := by
  unfold cutMapB
  simp only
  have hfm : ((tentsOf get W).foldl (fun m t => m.insert t.1 (cutPastB pb (groupIno (tentsOf get W)) t))
      ({} : Std.HashMap Nat (List Nat))) =
      (((tentsOf get W).map fun t => (t.1, cutPastB pb (groupIno (tentsOf get W)) t)).foldl
        (fun (m : Std.HashMap Nat (List Nat)) e => m.insert e.1 e.2) {}) := by
    rw [List.foldl_map]
  rw [hfm, Std.HashMap.getD_eq_getD_getElem?]
  let f : Nat → Option (List Nat) := fun x =>
    ((tentsOf get W).find? (·.1 == x)).map (cutPastB pb (groupIno (tentsOf get W)))
  have hf : ∀ u ∈ tentsOf get W, f u.1 = some (cutPastB pb (groupIno (tentsOf get W)) u) := by
    intro u hu
    show Option.map _ _ = _
    cases hfd : (tentsOf get W).find? (·.1 == u.1) with
    | none =>
      have := List.find?_eq_none.1 hfd u hu
      simp at this
    | some u' =>
      have hu' := List.mem_of_find?_eq_some hfd
      have he := List.find?_some hfd
      simp only [beq_iff_eq] at he
      rw [tents_uniq I hg hu' hu he]; rfl
  rw [insF_mem f (fun e he => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he; exact hf u hu)
    (List.mem_map.2 ⟨_, List.mem_map.2 ⟨t, ht, rfl⟩, rfl⟩), hf t ht]
  rfl

/-- An ancestor's tree op is in the base exactly when its change is an ancestor. -/
theorem baseB_iff (hk : ordOK st = true) {pb : ChangeId → ChangeId → Bool}
    (hp : ∀ a ∈ st.storeOrder.toList, pb a = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    {c : ChangeId} (hcs : c ∈ st.storeOrder.toList) {ca : ChangeId} {oa : CObj} (hoa : st.changes[ca]? = some oa)
    {ja : Nat} (hja : ja < (atKey oa.edits []).length) :
    (atKey oa.edits [])[ja].id ∈ st.base c [] ↔ pb c ca = true := by
  have hea : (atKey oa.edits [])[ja] ∈ oa.edits := (atKey_sub (List.getElem_mem hja)).1
  rw [hp c hcs, ← anc_iff I hk hcs]
  show _ ∈ sortIds _ ↔ _
  rw [mem_sortIds, List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, hx⟩
    have hd' : d ∈ st.env.anc.getD c {} := Std.TreeSet.mem_toList.1 hd
    obtain ⟨od, hod⟩ := FState.get_of_contains (I.ancReg c d hd')
    rw [I.treeIds d od hod] at hx
    obtain ⟨e, he, hid⟩ := List.mem_map.1 hx
    obtain ⟨hdc, -⟩ := I.uniq hod hoa (atKey_sub he).1 hea hid
    subst hdc
    exact Std.TreeSet.mem_iff_contains.1 hd'
  · intro h
    refine ⟨ca, Std.TreeSet.mem_toList.2 (Std.TreeSet.mem_iff_contains.2 h), ?_⟩
    rw [I.treeIds ca oa hoa]
    exact List.mem_map.2 ⟨_, List.getElem_mem hja, rfl⟩

/-- **A cut pb answers happens-beforeB as the full pb does**, for an op on the same inode. -/
theorem cutB_contains (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {pb : ChangeId → ChangeId → Bool}
    (hp : ∀ a ∈ st.storeOrder.toList, pb a = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    {W : List ChangeId}
    {c : ChangeId} {o : CObj} (ho : st.changes[c]? = some o) {j : Nat} (hj : j < (atKey o.edits []).length)
    {ca : ChangeId} (hcaW : ca ∈ W) {oa : CObj} (hoa : st.changes[ca]? = some oa) {ja : Nat}
    (hja : ja < (atKey oa.edits []).length)
    (hino : ino (atKey oa.edits [])[ja] = ino (atKey o.edits [])[j]) :
    (cutPastB pb (groupIno (tentsOf get W)) ((atKey o.edits [])[j].id, c, j, (atKey o.edits [])[j])).contains
        (atKey oa.edits [])[ja].id =
      ((((atKey o.edits []).take j).map (·.id)).reverse ++ st.base c []).contains (atKey oa.edits [])[ja].id := by
  have hcs : c ∈ st.storeOrder.toList := (I.ordMem c).2 (I.contains_of ho)
  have hta := tent_mem hg hcaW hoa hja
  apply Bool.eq_iff_iff.2
  -- As in `cut_contains`: newest first, so swap the append back for the rest of the proof.
  rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_append, List.mem_reverse, or_comm,
    baseB_iff I hk hp hcs hoa hja, take_iff I ho hoa hja]
  unfold cutPastB
  simp only [List.mem_map, List.mem_filter, mem_groupIno]
  constructor
  · rintro ⟨t, ⟨⟨ht, -⟩, hb⟩, hid⟩
    have := tents_uniq I hg ht hta hid
    subst this
    simpa [beforeB] using hb
  · intro h
    refine ⟨_, ⟨⟨hta, hino⟩, ?_⟩, rfl⟩
    simp only [beforeB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact h

/-- **The head tree from its writers is the head's with each pb cut.** -/
theorem treeDB_eq {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    (pb : ChangeId → ChangeId → Bool)
    (HF : st.head.get [] = Mochi.Disk.headFold st [])
    {W : List ChangeId} (hW : W = st.main.toList.filter fun i => decide ([] ∈ st.writesOf i)) :
    treeDB get pb W = (st.head.get []).treeOps.toList.map (cut (cutMapB get pb W)) := by
  unfold treeDB
  rw [HF, headFold_tree, ← hW]
  apply treeFold_cut
  intro c hc
  have hcm : c ∈ st.main.toList := by rw [hW] at hc; exact (List.mem_filter.1 hc).1
  obtain ⟨o, ho⟩ := FState.get_of_contains (I.mainReg c hcm)
  unfold opsD
  rw [hg c, ho]
  apply Array.ext'
  rw [Array.toList_map, I.treeOps c o ho, treeExp_cut]

/-- **The cut keepsB happens-beforeB on each inode.** -/
theorem keepsB (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {pb : ChangeId → ChangeId → Bool}
    (hp : ∀ a ∈ st.storeOrder.toList, pb a = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    (HF : st.head.get [] = Mochi.Disk.headFold st [])
    {W : List ChangeId} (hW : W = st.main.toList.filter fun i => decide ([] ∈ st.writesOf i)) :
    Keeps (st.head.get []).treeOps.toList (cut (cutMapB get pb W)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  have shape : ∀ x ∈ (st.head.get []).treeOps.toList, ∃ c ∈ W, ∃ o, st.changes[c]? = some o ∧
      ∃ j, ∃ h : j < (atKey o.edits []).length, x = ⟨(atKey o.edits [])[j].id, (atKey o.edits [])[j].traw,
        (((atKey o.edits []).take j).map (·.id)).reverse ++ st.base c []⟩ := by
    intro x hx
    rw [HF, headFold_tree, ← hW] at hx
    rcases treeFold_mem _ W #[] {} x hx with h | ⟨c, hc, hxc⟩
    · simp at h
    · have hcm : c ∈ st.main.toList := by rw [hW] at hc; exact (List.mem_filter.1 hc).1
      obtain ⟨o, ho⟩ := FState.get_of_contains (I.mainReg c hcm)
      exact ⟨c, hc, o, ho, treeOp_shape I ho hxc⟩
  intro a ha b hb hab
  obtain ⟨ca, hcaW, oa, hoa, ja, hja, rfl⟩ := shape a ha
  obtain ⟨c, hcW, o, ho, j, hj, rfl⟩ := shape b hb
  show ((cutMapB get pb W).getD _ []).contains _ = List.contains _ _
  rw [cutMapB_get I hg pb (tent_mem hg hcW ho hj)]
  exact cutB_contains I hk hg hp ho hj hcaW hoa hja (by rw [← inode_ino, ← inode_ino]; exact hab)

/-- **The site's files, from the head tree's writers.** -/
theorem files_treeDB (hk : ordOK st = true) {get : ChangeId → Option CObj} (hg : ∀ i, get i = st.changes[i]?)
    {pb : ChangeId → ChangeId → Bool}
    (hp : ∀ a ∈ st.storeOrder.toList, pb a = (pastOf (depsOf st) st.storeOrder.toList a).contains)
    (HF : st.head.get [] = Mochi.Disk.headFold st [])
    {W : List ChangeId} (hW : W = st.main.toList.filter fun i => decide ([] ∈ st.writesOf i))
    (src : Mochi.Forge.Repo.Src) (hs : src.tree = (st.head.get []).treeOps.toList) :
    Mochi.Forge.Repo.files src = Mochi.Forge.Repo.files { src with tree := treeDB get pb W } := by
  unfold Mochi.Forge.Repo.files
  simp only
  rw [treeDB_eq I hg pb HF hW, flatten_map (keepsB I hk hg hp HF hW), hs]
  simp only [liveFiles_map (g := cut (cutMapB get pb W)) (fun _ => rfl) (fun _ => rfl)]

end

end Mochi.Forge.HeadTree
