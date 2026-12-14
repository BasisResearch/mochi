import Mochi.Impl.Fast.Proof.StoreSubmit

/-! A shared line history can be skipped during a dependency merge. The
membership invariant is carried as an erased proof, established from the
empty store and preserved even by malformed submitted changes. -/
namespace Mochi.Impl.Fast

namespace FL

theorem apply_hasOK (E : Env) (l : List Nat) (s : FL) (h : LP.HasOK s) :
    LP.HasOK (apply E l s) := by
  induction l generalizing s with
  | nil => exact h
  | cons i l ih =>
    rw [LP.apply_cons]
    split
    · exact ih _ h
    · unfold LP.stepI
      split
      · exact ih _ (LP.hasOK_step h)
      · exact ih _ h

theorem apply_present (E : Env) (l : List Nat) (s : FL)
    (h : ∀ i ∈ l, s.has.contains i = true) : apply E l s = s := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [LP.apply_cons, h i (by simp)]
    exact ih (fun j hj => h j (by simp [hj]))

/-- `withPtrEq` accelerates the exact list comparison; no pointer inequality
is used as evidence that histories differ. -/
def sameHistory (a b : FL) : Bool :=
  withPtrEq a.opsRev b.opsRev (fun _ => a.opsRev == b.opsRev)
    (fun h => by rw [h]; exact beq_self_eq_true _)

theorem sameHistory_eq (a b : FL) : sameHistory a b = (a.opsRev == b.opsRev) := rfl

def joinShared (E : Env) (a b : FL) (ha : LP.HasOK a) : FL :=
  if sameHistory a b then a else join E a b

theorem joinShared_eq (E : Env) (a b : FL) (ha : LP.HasOK a) :
    joinShared E a b ha = join E a b := by
  unfold joinShared
  split
  · rename_i h
    have he : a.opsRev = b.opsRev := eq_of_beq h
    unfold join
    split
    · rfl
    · symm
      apply apply_present
      intro i hi
      apply (ha i).2
      simpa only [ops, he] using hi
  · rfl

theorem join_hasOK (E : Env) (a b : FL) (ha : LP.HasOK a) :
    LP.HasOK (join E a b) := by
  unfold join
  split
  · exact ha
  · exact apply_hasOK E _ a ha

end FL

def MapHas (m : PMapF) : Prop := ∀ p, LP.HasOK (m.get p).asLines
def FState.SnapsHave (st : FState) : Prop := ∀ d, MapHas (st.snaps.getD d {})

theorem empty_asLines_has (p : Path) : LP.HasOK (FRC.empty p).asLines := by
  cases p <;> exact LP.hasOK_empty

theorem mapHas_empty : MapHas {} := by
  intro p
  simpa only [PMapF.get, Std.HashMap.getD_empty] using empty_asLines_has p

theorem mapHas_insert {m : PMapF} (hm : MapHas m) (p : Path) (r : FRC)
    (hr : LP.HasOK r.asLines) : MapHas (m.insert p r) := by
  intro q
  simp only [PMapF.get, Std.HashMap.getD_insert]
  split
  · exact hr
  · exact hm q

theorem join_asLines_has (E : Env) (p : Path) (a b : FRC) (ha : LP.HasOK a.asLines) :
    LP.HasOK (FRC.join E p a b).asLines := by
  cases p with
  | nil =>
    change LP.HasOK (FRC.applyTree b.treeOps a).asLines
    cases a <;> exact LP.hasOK_empty
  | cons k ks => exact FL.join_hasOK E a.asLines b.asLines ha

def FRC.joinShared (E : Env) (p : Path) (a b : FRC) (ha : LP.HasOK a.asLines) : FRC :=
  match p with
  | [] => FRC.applyTree b.treeOps a
  | _ :: _ => .lines (FL.joinShared E a.asLines b.asLines ha)

theorem FRC.joinShared_eq (E : Env) (p : Path) (a b : FRC) (ha : LP.HasOK a.asLines) :
    FRC.joinShared E p a b ha = FRC.join E p a b := by
  cases p <;> simp only [FRC.joinShared, FRC.join, FL.joinShared_eq]

namespace FState

theorem snapsHave_default (os : FObjs) : SnapsHave { (default : FState) with objs := os } := by
  intro d
  change MapHas (({} : Std.HashMap ChangeId PMapF).getD d {})
  rw [Std.HashMap.getD_empty]
  exact mapHas_empty

theorem applyOwn_has (st : FState) (i : ChangeId) (p : Path) (r : FRC)
    (hr : LP.HasOK r.asLines) : LP.HasOK (st.applyOwn i p r).asLines := by
  cases p with
  | nil =>
    change LP.HasOK (FRC.applyTree (st.treeOps.getD i #[]) r).asLines
    cases r <;> exact LP.hasOK_empty
  | cons k ks => exact FL.apply_hasOK st.env _ r.asLines hr

theorem mergeSnaps_has (st : FState) (hs : st.SnapsHave) (p : Path) :
    ∀ ds, LP.HasOK (st.mergeSnaps p ds).asLines
  | [] => empty_asLines_has p
  | [d] => hs d p
  | d :: d' :: ds => join_asLines_has st.env p _ _ (hs d p)

theorem landMap_has (st : FState) (hs : st.SnapsHave) (i : ChangeId) (ds : List ChangeId) :
    MapHas (st.landMap i ds) := by
  have hf (ks : List Path) (m : PMapF) (hm : MapHas m) (base : Path → FRC)
      (hb : ∀ p, LP.HasOK (base p).asLines) :
      MapHas (ks.foldl (fun m p => m.insert p (st.applyOwn i p (base p))) m) := by
    induction ks generalizing m with
    | nil => exact hm
    | cons p ks ih => exact ih _ (mapHas_insert hm p _ (st.applyOwn_has i p _ (hb p)))
  unfold landMap
  split
  · rename_i d
    exact hf _ _ (hs d) _ (hs d)
  · exact hf _ _ mapHas_empty _ (st.mergeSnaps_has hs · _)

theorem snapsHave_submit {st next : FState} {o : CObj} (hs : st.SnapsHave)
    (h : st.submit o = some next) : next.SnapsHave := by
  intro d
  rw [(submit_facts h).snaps]
  exact hs d

theorem snapsHave_land {st next : FState} {i : ChangeId} (hs : st.SnapsHave)
    (h : st.land i = some next) : next.SnapsHave := by
  unfold land at h
  cases ho : st.changes[i]? with
  | none => simp [ho] at h
  | some o =>
    simp only [ho, bind, Option.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
        intro d
        simp only [Std.HashMap.getD_insert]
        split
        · exact st.landMap_has hs i o.deps
        · exact hs d

/-- Only dependency merges use the shortcut; head updates remain the original
operation, and insertion order into every map is unchanged. -/
def mergeShared (st : FState) (hs : st.SnapsHave) (p : Path) : List ChangeId → FRC
  | [] => FRC.empty p
  | [d] => st.snapAt d p
  | d :: d' :: ds => FRC.joinShared st.env p (st.snapAt d p)
      (mergeShared st hs p (d' :: ds)) (hs d p)

theorem mergeShared_eq (st : FState) (hs : st.SnapsHave) (p : Path) :
    ∀ ds, st.mergeShared hs p ds = st.mergeSnaps p ds
  | [] => rfl
  | [_] => rfl
  | d :: d' :: ds => by
    simp only [mergeShared, mergeSnaps, mergeShared_eq st hs p (d' :: ds)]
    exact FRC.joinShared_eq st.env p _ _ (hs d p)

def landMapShared (st : FState) (hs : st.SnapsHave) (i : ChangeId) : List ChangeId → PMapF
  | [d] => (st.writesOf i).foldl (fun m p => m.insert p (st.applyOwn i p (st.snapAt d p))) (st.snaps.getD d {})
  | ds =>
    let K := dedupT (ds.flatMap (fun d => (st.snaps.getD d {}).toList.map (·.1)) ++ st.writesOf i) ∅
    K.foldl (fun m p => m.insert p (st.applyOwn i p (st.mergeShared hs p ds))) {}

theorem landMapShared_eq (st : FState) (hs : st.SnapsHave) (i : ChangeId) (ds : List ChangeId) :
    st.landMapShared hs i ds = st.landMap i ds := by
  rw [← landMapD_eq]
  unfold landMapShared landMapD
  split <;> simp only [mergeShared_eq]

def landShared (i : ChangeId) (st : FState) (hs : st.SnapsHave) : Option FState := do
  let o ← st.changes[i]?
  if st.mainSet.contains i then none
  if !(o.deps.all st.mainSet.contains) then none
  let m := st.landMapShared hs i o.deps
  let hh := st.landHead i o.deps m
  some { st with
    main := st.main.push i
    mainSet := st.mainSet.insert i
    snaps := st.snaps.insert i m
    head := hh.1
    headIs := hh.2 }

theorem landShared_eq (i : ChangeId) (st : FState) (hs : st.SnapsHave) :
    st.landShared i hs = st.land i := by
  simp only [landShared, land, landMapShared_eq]

end FState
end Mochi.Impl.Fast
