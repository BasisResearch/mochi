import Mochi.Impl.Fast.Proof.CkptFull

/-!
# A checkpoint stands for a state

`GoodCk k B`: checkpoint `k` describes the fully loaded state `B` (its
stripped changes, landing log, head ops, texts, object hashes).

* `toCkpt_good`: the checkpoint of any state related to `B` describes `B`;
* `toState_rel`: a checkpoint describing a state `B` of `FGood` files
  rebuilds a state related to `B` (line snapshots are canonical, tree ops
  are determined by their ids).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

structure GoodCk (k : Ckpt) (B : FState) : Prop where
  version : k.version = ckptVersion
  changes : k.changes = B.stripped
  main : k.main = B.main.toList
  headIs : k.headIs = B.headIs
  headKeys : (k.head.map (·.1)).Nodup
  headIds : ∀ p ids, (p, ids) ∈ k.head → ids = (B.head.get p).ids.toList
  headNone : ∀ p, p ∉ k.head.map (·.1) → FRC.Eqv (B.head.get p) (FRC.empty p)
  texts : ∀ x : Nat, (k.texts.foldl (fun m (i, b) => m.insert i b) ({} : Std.HashMap Nat ByteArray))[x]? = B.texts[x]?
  hashes : k.hashes = B.objs.objs.map (·.1)

/-! ## Hash map folds -/

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {x : α} {v : β} :
    ∀ {L : List (α × β)}, L.lookup x = some v → (x, v) ∈ L
  | [], h => by cases h
  | (a, b) :: L, h => by
    rw [List.lookup_cons] at h
    split at h
    · next he => simp at he; subst he; cases h; exact .head _
    · exact .tail _ (lookup_mem h)

theorem lookup_none {α β : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {L : List (α × β)}, L.lookup x = none → x ∉ L.map (·.1)
  | [], _ => List.not_mem_nil
  | (a, b) :: L, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h
    · next he =>
      intro hm
      rcases List.mem_cons.1 hm with hm | hm
      · simp at hm; subst hm; simp at he
      · exact lookup_none h hm

theorem foldl_insert_get {α β γ : Type} [BEq α] [Hashable α] [LawfulBEq α] (f : α → β → γ) :
    ∀ (L : List (α × β)) (m : Std.HashMap α γ), (L.map (·.1)).Nodup → ∀ x,
      (L.foldl (fun m (p : α × β) => match p with | (i, b) => m.insert i (f i b)) m)[x]? =
        ((L.lookup x).map (f x)).or m[x]?
  | [], m, _, x => by simp
  | (a, b) :: L, m, hn, x => by
    rw [List.foldl_cons, foldl_insert_get f L _ (List.nodup_cons.1 hn).2 x]
    simp only [List.lookup_cons, Std.HashMap.getElem?_insert]
    by_cases hx : x = a
    · subst hx
      have : L.lookup x = none := by
        cases h : L.lookup x with
        | none => rfl
        | some v =>
          exfalso
          exact (List.nodup_cons.1 hn).1 (List.mem_map_of_mem (f := (·.1)) (lookup_mem h))
      simp [this]
    · have h1 : (x == a) = false := by simpa using hx
      have h2 : (a == x) = false := by simpa using Ne.symm hx
      simp [h1, h2]

theorem toList_keys_nodup {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (m : Std.HashMap α β) : (m.toList.map (·.1)).Nodup := by
  rw [Std.HashMap.map_fst_toList_eq_keys]; exact Std.HashMap.nodup_keys

theorem hashSet_foldl_contains : ∀ (l : List Nat) (s : Std.HashSet Nat) (i : Nat),
    (l.foldl (fun s i => s.insert i) s).contains i = (i ∈ l || s.contains i)
  | [], s, i => by simp
  | a :: l, s, i => by
    rw [List.foldl_cons, hashSet_foldl_contains l _ i, Std.HashSet.contains_insert]
    by_cases h : i = a
    · subst h; simp
    · have : (a == i) = false := by simpa using Ne.symm h
      simp [h, this]

/-! ## The checkpoint of a related state -/

theorem toCkpt_good {A B : FState} (R : FState.CkRel A B) (n m : Nat) (l : Bytes) :
    GoodCk (A.toCkpt n m l) B where
  version := rfl
  changes := by
    show A.storeOrder.toList.filterMap _ = B.storeOrder.toList.filterMap _
    rw [R.storeOrder]
    congr 1; funext c; exact R.changes c
  main := by show A.main.toList = _; rw [R.main]
  headIs := R.headIs
  headKeys := by
    show ((A.head.toList.map fun (p, r) => (p, r.ids.toList)).map (·.1)).Nodup
    rw [List.map_map]
    exact toList_keys_nodup A.head
  headIds := by
    intro p ids hm
    obtain ⟨⟨q, r⟩, hq, he⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hg := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hq
    rw [← (R.head q).ids]
    unfold PMapF.get
    rw [Std.HashMap.getD_eq_getD_getElem?, hg]; rfl
  headNone := by
    intro p hp
    have hn : A.head[p]? = none := by
      cases h : A.head[p]? with
      | none => rfl
      | some r =>
        exfalso; apply hp
        show p ∈ (A.head.toList.map fun (p, r) => (p, r.ids.toList)).map (·.1)
        rw [List.map_map]
        exact List.mem_map.2 ⟨(p, r), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 h, rfl⟩
    have : A.head.get p = FRC.empty p := by
      unfold PMapF.get; rw [Std.HashMap.getD_eq_getD_getElem?, hn]; rfl
    exact (R.head p).symm.trans (this ▸ FRC.Eqv.refl _)
  texts := by
    intro x
    show (A.texts.toList.foldl (fun m (i, b) => m.insert i b) ({} : Std.HashMap Nat ByteArray))[x]? = _
    have := foldl_insert_get (fun (_ : Nat) (b : ByteArray) => b) A.texts.toList {} (toList_keys_nodup _) x
    simp only [Option.map_id'] at this
    rw [this, toList_lookup, ← R.texts]
    simp
  hashes := by
    show A.objs.objs.map (·.1) = _
    rw [← FObjs.view_keys, ← FObjs.view_keys]; exact R.objs.keys

/-! ## Rebuilding -/

def treeIndex (T : Std.HashMap ChangeId (Array Tree.Op)) : Std.HashMap Nat Tree.Op :=
  T.fold (fun m _ ops => ops.foldl (fun m o => m.insert o.id o) m) {}

theorem ins_keep (o : Tree.Op) : ∀ (l : List Tree.Op) (m : Std.HashMap Nat Tree.Op),
    (∀ y ∈ l, y.id = o.id → y = o) → m[o.id]? = some o →
      (l.foldl (fun m o => m.insert o.id o) m)[o.id]? = some o
  | [], _, _, h => h
  | y :: l, m, hu, h => by
    rw [List.foldl_cons]
    refine ins_keep o l _ (fun z hz => hu z (.tail _ hz)) ?_
    rw [Std.HashMap.getElem?_insert]
    split
    · next he => simp at he; rw [hu y (.head _) he]
    · exact h

theorem ins_get (o : Tree.Op) : ∀ (l : List Tree.Op) (m : Std.HashMap Nat Tree.Op),
    (∀ y ∈ l, y.id = o.id → y = o) → o ∈ l → (l.foldl (fun m o => m.insert o.id o) m)[o.id]? = some o
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: l, m, hu, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with h1 | h
    · subst h1
      exact ins_keep _ l _ (fun z hz => hu z (.tail _ hz)) (by simp)
    · exact ins_get o l _ (fun z hz => hu z (.tail _ hz)) h

theorem treeIndex_get (T : Std.HashMap ChangeId (Array Tree.Op)) (o : Tree.Op)
    (hu : ∀ (c : ChangeId) (arr : Array Tree.Op) (y : Tree.Op), T[c]? = some arr → y ∈ arr.toList → y.id = o.id → y = o)
    {c : ChangeId} {arr : Array Tree.Op} (hc : T[c]? = some arr) (ho : o ∈ arr.toList) :
    (treeIndex T)[o.id]? = some o := by
  unfold treeIndex
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hmem : (c, arr) ∈ T.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hc
  have hu' : ∀ e ∈ T.toList, ∀ y ∈ e.2.toList, y.id = o.id → y = o := fun e he y hy =>
    hu e.1 e.2 y (Std.HashMap.mem_toList_iff_getElem?_eq_some.1 he) hy
  generalize T.toList = E at hmem hu'
  have keep : ∀ (E : List (ChangeId × Array Tree.Op)) (m : Std.HashMap Nat Tree.Op),
      (∀ e ∈ E, ∀ y ∈ e.2.toList, y.id = o.id → y = o) → m[o.id]? = some o →
      (E.foldl (fun a b => b.2.foldl (fun m o => m.insert o.id o) a) m)[o.id]? = some o := by
    intro E
    induction E with
    | nil => intro m _ h; exact h
    | cons e E ih =>
      intro m hE h
      rw [List.foldl_cons]
      refine ih _ (fun e' he' => hE e' (.tail _ he')) ?_
      rw [← Array.foldl_toList]
      exact ins_keep o _ _ (hE e (.head _)) h
  generalize ({} : Std.HashMap Nat Tree.Op) = m
  induction E generalizing m with
  | nil => exact absurd hmem List.not_mem_nil
  | cons e E ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hmem with rfl | hmem
    · refine keep E _ (fun e' he' => hu' e' (.tail _ he')) ?_
      rw [← Array.foldl_toList]
      exact ins_get o _ _ (hu' _ (.head _)) ho
    · exact ih hmem (fun e' he' => hu' e' (.tail _ he')) _

/-- The rebuilt snapshot at one key. -/
def rebuild (E : Env) (T : Std.HashMap Nat Tree.Op) (p : Path) (ids : List Nat) : FRC :=
  match p with
  | [] => .tree (ids.filterMap (T[·]?)).toArray (ids.foldl (fun s i => s.insert i) {})
  | _ :: _ => .lines (FL.apply E ids FL.empty)

theorem rebuild_eqv {O L : Bytes} {B : FState} (G : FGood O L B) (p : Path) :
    FRC.Eqv (rebuild B.env (treeIndex B.treeOps) p (B.head.get p).ids.toList) (B.head.get p) := by
  have I := G.inv
  cases p with
  | nil =>
    obtain ⟨ops, has, he⟩ := G.shape.1 []
    have hok := (I.headOK []).1
    have htree := I.headTree
    rw [he] at hok htree ⊢
    simp only [FRC.ids, Array.toList_map, rebuild]
    refine ⟨?_, ?_, rfl⟩
    · show (List.filterMap _ (List.map _ ops.toList)).toArray = ops
      rw [List.filterMap_map]
      have : ∀ o ∈ ops.toList, ((fun x => (treeIndex B.treeOps)[x]?) ∘ (·.id)) o = some o := by
        intro o ho
        obtain ⟨c, hc, hoc⟩ := htree o ho
        have hT : B.treeOps[c]? = some (B.treeOps.getD c #[]) := by
          cases h : B.treeOps[c]? with
          | none => rw [Std.HashMap.getD_eq_getD_getElem?, h] at hoc; cases hoc
          | some arr => rw [Std.HashMap.getD_eq_getD_getElem?, h]; rfl
        refine treeIndex_get _ o (fun c' arr y hc' hy hid => ?_) hT hoc
        have hcc : B.changes.contains c' = true := G.tkeys c' (by
          rw [Std.HashMap.contains_eq_isSome_getElem?, hc']; rfl)
        have hy' : y ∈ (B.treeOps.getD c' #[]).toList := by
          rw [Std.HashMap.getD_eq_getD_getElem?, hc']; exact hy
        exact I.treeOp_uniq ⟨c', hcc, hy'⟩ ⟨c, hc, hoc⟩ hid
      rw [filterMap_congr' this]; simp
    · funext i
      simp only [FRC.hasC]
      rw [hashSet_foldl_contains]
      cases h : has.contains i
      · have : i ∉ ops.toList.map (·.id) := fun hm => by rw [(hok i).2 hm] at h; cases h
        simp [this]
      · simp [(hok i).1 h]
  | cons k ks =>
    obtain ⟨s, he⟩ := G.shape.1 (k :: ks)
    have hc := (I.headOK (k :: ks)).1
    rw [he] at hc ⊢
    simp only [FRC.ids, List.toList_toArray, rebuild, FRC.asLines] at hc ⊢
    rw [← hc]; exact FRC.Eqv.refl _

theorem rebuild_get {O L : Bytes} {B : FState} (G : FGood O L B) (k : Ckpt) (hk : GoodCk k B) (p : Path) :
    FRC.Eqv ((k.head.foldl (fun h (q, ids) => h.insert q (rebuild B.env (treeIndex B.treeOps) q ids))
      ({} : PMapF)).get p) (B.head.get p) := by
  unfold PMapF.get
  rw [Std.HashMap.getD_eq_getD_getElem?,
    foldl_insert_get (fun q ids => rebuild B.env (treeIndex B.treeOps) q ids) k.head {} hk.headKeys p]
  cases h : k.head.lookup p with
  | none =>
    simp only [Option.map_none, Option.none_or, Std.HashMap.getElem?_empty, Option.getD_none]
    exact (hk.headNone p (lookup_none h)).symm
  | some ids =>
    simp only [Option.map_some, Option.some_or, Option.getD_some]
    rw [hk.headIds p ids (lookup_mem h)]
    exact rebuild_eqv G p

theorem orel_hashes (Q : Bytes → Prop) : ∀ (l : List (Cli.Hash × Bytes)), (∀ p ∈ l, Q p.2) →
    ORel Q (l.map (·.1) |>.map (·, [])) l
  | [], _ => .nil
  | p :: l, h => .cons rfl (.inr ⟨rfl, h p (.head _)⟩) (orel_hashes Q l fun q hq => h q (.tail _ hq))

/-- A checkpoint describing the state of `FGood` files rebuilds a related state. -/
theorem toState_rel {O L : Bytes} {B : FState} (G : FGood O L B) {k : Ckpt} (hk : GoodCk k B) :
    ∃ A0, k.toState = some A0 ∧ FState.CkRel A0 B ∧ A0.objs = ⟨k.hashes.map (·, ByteArray.empty)⟩ := by
  obtain ⟨S, hS, e1, e2, e3, e4, e5, e6, e7, e8⟩ := G.sub
  have I := G.inv
  unfold Ckpt.toState
  rw [hk.version, hk.changes]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hS]
  refine ⟨_, rfl, ?_, rfl⟩
  have hH : ∀ p, FRC.Eqv ((k.head.foldl (fun h (q, ids) => h.insert q (rebuild S.env (treeIndex S.treeOps) q ids))
      ({} : PMapF)).get p) (B.head.get p) := by
    rw [e1, e2]; exact rebuild_get G k hk
  refine ⟨e1, e2, e3, e4, e5, e6, e7, fun c => ?_, hk.texts, ?_, fun c => ?_, hk.headIs, hH, ?_, ?_⟩
  · show (S.changes[c]?).map CObj.strip = _
    rw [e8, Option.map_map]; rfl
  · show k.main.toArray = B.main
    rw [hk.main, Array.toArray_toList]
  · show (k.main.foldl (fun s i => s.insert i) ({} : Std.HashSet ChangeId)).contains c = _
    rw [hashSet_foldl_contains, hk.main]
    cases h : B.mainSet.contains c
    · have : c ∉ B.main.toList := fun hm => by rw [(I.mainSet c).2 hm] at h; cases h
      simp [this]
    · simp [(I.mainSet c).1 h]
  · intro h hh p
    have hs := (I.headIs h hh).2 p
    show FRC.Eqv (((match k.headIs with
      | some h => ({} : Std.HashMap ChangeId PMapF).insert h _
      | none => {}).getD h {}).get p) _
    rw [hk.headIs, hh, ← hs]
    simp only [Std.HashMap.getD_insert, beq_self_eq_true, if_true]
    exact hH p
  · show ORel _ ((k.hashes.map (·, ByteArray.empty)).map fun p => (p.1, p.2.toList)) _
    rw [List.map_map, hk.hashes, ← FObjs.view_keys]
    have : (fun p : Cli.Hash × ByteArray => (p.1, p.2.toList)) ∘ (·, ByteArray.empty) =
        fun h : Cli.Hash => (h, ([] : Bytes)) := by
      funext h; simp
    rw [this]
    exact orel_hashes _ _ G.store

end Mochi.Impl.Fast
