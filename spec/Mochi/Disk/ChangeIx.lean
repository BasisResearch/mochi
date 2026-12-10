import Mochi.Impl.Fast.LoadB

/-!
# C27 S1a: one change, read from the object file through an index

C27-T (Kiran's bar): the daemon under 1 GB on Cove, so a change is read from
`.mochi/objects` when it is needed, not held in `FState.changes` (on Cove the
loaded state is ~3.6 GB, C16-R-load). The index is a list of
`(change id, payload offset, payload length)`, one entry per `submit` record of
the log, made with memory in proportion to the number of changes (`ixOf`: one
hash per object frame, one decode per submitted object at a time).

* `get_foldl_put`: the object table `FState.load` builds answers `get h` with
  the first object frame whose hash is `h`.
* `changes_load`: after `FState.load`, `st.changes[i]?` is the first submitted
  object with id `i` (`changesSpec`), a function of the two files only.
* `changeAt_ixOf`: reading change `i` through the index (`changeAt`: one frame
  decoded) is `changesSpec`, so **`changeAt_eq`: it is `st.changes[i]?` of the
  loaded state.**
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec

/-! ## A: the object table -/

theorem get_cons (h k : Cli.Hash) (x : ByteArray) (l : List (Cli.Hash × ByteArray)) :
    FObjs.get ⟨(k, x) :: l⟩ h = if h = k then some x else FObjs.get ⟨l⟩ h := by
  unfold FObjs.get
  simp only [List.lookup]
  have hb : (@BEq.beq _ instBEqOfDecidableEq h k) = decide (h = k) := rfl
  rw [hb]
  by_cases e : h = k <;> simp [e]

/-- **The table answers with the first frame of that hash.** -/
theorem get_foldl_put : ∀ (fs : List Bytes) (s s' : FObjs),
    fs.foldlM (fun s b => (FObjs.put b s).map (·.2)) s = some s' →
      ∀ h, s'.get h = (s.get h).or ((fs.find? (fun b => objHash b = h)).map List.toByteArray)
  | [], s, s', hf, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hf
    subst hf; simp
  | b :: fs, s, s', hf, h => by
    simp only [List.foldlM_cons, bind, Option.bind] at hf
    cases hp : FObjs.put b s with
    | none => rw [hp] at hf; cases hf
    | some ht =>
    obtain ⟨hb, t⟩ := ht
    rw [hp] at hf
    simp only [Option.map_some] at hf
    rw [get_foldl_put fs t s' hf h]
    unfold FObjs.put at hp
    simp only [List.find?_cons]
    cases hg : s.get (objHash b) with
    | some b' =>
      rw [hg] at hp
      simp only at hp
      split at hp
      · rename_i he
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        by_cases e : objHash b = h
        · subst e; simp [hg]
        · simp [e]
      · cases hp
    | none =>
      rw [hg] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      rw [get_cons]
      by_cases e : objHash b = h
      · subst e; simp [hg]
      · have e' : ¬ h = objHash b := fun x => e x.symm
        simp [e, e']

theorem get_empty (h : Cli.Hash) : ({} : FObjs).get h = none := rfl

/-! ## B: the changes after replay -/

/-- The object a record submits, from the object table. -/
def subObj (os : FObjs) : Record Cli.Hash → Option CObj
  | .submit h => os.getObj cobjC h
  | .land _ => none

theorem submit_changes {o : CObj} {st s : FState} (h : st.submit o = some s) :
    st.changes.contains o.id = false ∧ s.changes = st.changes.insert o.id o ∧ s.objs = st.objs := by
  unfold FState.submit at h
  split at h
  · cases h
  · rename_i hc
    cases h
    exact ⟨by simpa using hc, rfl, rfl⟩

theorem land_changes {i : ChangeId} {st s : FState} (h : st.land i = some s) :
    s.changes = st.changes ∧ s.objs = st.objs := by
  unfold FState.land at h
  cases ho : st.changes[i]? with
  | none => simp [ho] at h
  | some o =>
    simp only [ho, Option.bind_some, bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩

/-- **Replay's changes**: the ones before, then the first submitted object with that id. -/
theorem changes_replay : ∀ (rs : List (Record Cli.Hash)) (st st' : FState),
    rs.foldlM FState.replay st = .ok st' →
      st'.objs = st.objs ∧
      ∀ i, st'.changes[i]? = (st.changes[i]?).or ((rs.filterMap (subObj st.objs)).find? (·.id == i))
  | [], st, st', h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨rfl, fun i => by simp⟩
  | r :: rs, st, st', h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hr : FState.replay st r with
    | error e => rw [hr] at h; cases h
    | ok t =>
    rw [hr] at h
    obtain ⟨ho, hc⟩ := changes_replay rs t st' h
    cases r with
    | land c =>
      unfold FState.replay at hr
      simp only [bind, Except.bind] at hr
      cases hl : st.land c with
      | none => rw [hl] at hr; cases hr
      | some s =>
      rw [hl] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      obtain ⟨e1, e2⟩ := land_changes hl
      refine ⟨ho.trans e2, fun i => ?_⟩
      rw [hc i]
      simp only [List.filterMap_cons, subObj, e1, e2]
    | submit hh =>
      unfold FState.replay at hr
      simp only [bind, Except.bind] at hr
      cases hg : st.objs.getObj cobjC hh with
      | none => rw [hg] at hr; cases hr
      | some o =>
      rw [hg] at hr
      simp only at hr
      cases hs : st.submit o with
      | none => rw [hs] at hr; cases hr
      | some s =>
      rw [hs] at hr
      simp only [pure, Except.pure, Except.ok.injEq] at hr
      subst hr
      obtain ⟨hnc, e1, e2⟩ := submit_changes hs
      refine ⟨ho.trans e2, fun i => ?_⟩
      rw [hc i]
      simp only [e1, e2, List.filterMap_cons, subObj, hg, List.find?_cons]
      by_cases e : o.id = i
      · subst e
        have : st.changes[o.id]? = none := by
          exact Std.HashMap.getElem?_eq_none_of_contains_eq_false hnc
        simp [this]
      · have e' : (o.id == i) = false := by simp [e]
        simp [Std.HashMap.getElem?_insert, e, e']

/-- The changes of a store, from its files: the first submitted object with each id. -/
def changesSpec (fs : List Bytes) (rs : List (Record Cli.Hash)) (i : ChangeId) : Option CObj :=
  (rs.filterMap fun r => match r with
    | .submit h => (fs.find? (fun b => objHash b = h)).bind cobjC.decode
    | .land _ => none).find? (·.id == i)

theorem getObj_table {fs : List Bytes} {os : FObjs}
    (h : fs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} = some os) (hh : Cli.Hash) :
    os.getObj cobjC hh = (fs.find? (fun b => objHash b = hh)).bind cobjC.decode := by
  unfold FObjs.getObj
  rw [get_foldl_put fs {} os h hh, get_empty]
  cases fs.find? (fun b => objHash b = hh) with
  | none => rfl
  | some b => simp [toList_toByteArray]

/-- **After `FState.load`, the changes are `changesSpec` of the files.** -/
theorem changes_load {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (i : ChangeId) :
    st.changes[i]? = changesSpec (readFrames o).1 ((readRecords Codec.bytes l).1.getD []) i := by
  unfold FState.load at h
  rcases hf : readFrames o with ⟨fs, otail⟩
  rcases hrr : readRecords Codec.bytes l with ⟨rs?, ok⟩
  simp only [hf, hrr] at h
  cases ht : otail.isEmpty <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases ho : fs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} with
  | none => simp [ho] at h
  | some os =>
  simp only [ho] at h
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases hrs : rs? with
  | none => simp [hrs] at h
  | some rs =>
  simp only [hrs] at h
  obtain ⟨-, hc⟩ := changes_replay rs _ st h
  rw [hc i]
  simp only [Option.getD_some]
  have e0 : (({ (default : FState) with objs := os } : FState).changes[i]?) = none :=
    Std.HashMap.getElem?_empty
  rw [e0, Option.none_or]
  unfold changesSpec
  congr 2
  funext r
  cases r with
  | submit hh => exact getObj_table ho hh
  | land _ => rfl

/-! ## C: the index, on the files' bytes -/

/-- `unframeB` with the payload's position and length. -/
def unframeLocB (arr : ByteArray) (i : Nat) : Option ((Nat × Nat) × Nat) :=
  match BCodec.decNatB arr i with
  | none => none
  | some (n, j) =>
    if (arr.extract (j + n) (j + n + 8)).toList = checksumB (arr.extract j (j + n)) then
      some ((j, n), j + n + 8) else none

theorem unframeB_loc (arr : ByteArray) (i : Nat) :
    unframeB arr i = (unframeLocB arr i).map fun q => (arr.extract q.1.1 (q.1.1 + q.1.2), q.2) := by
  unfold unframeB unframeLocB
  cases BCodec.decNatB arr i with
  | none => rfl
  | some nj =>
    obtain ⟨n, j⟩ := nj
    simp only
    split <;> rfl

/-- The payloads' positions and lengths (`readFramesB`). -/
def readLocsB (arr : ByteArray) (i : Nat) : List (Nat × Nat) :=
  match h : unframeLocB arr i with
  | some (q, k) =>
    have : i < k ∧ k ≤ arr.size := by
      have hu : unframeB arr i = some (arr.extract q.1 (q.1 + q.2), k) := by
        rw [unframeB_loc, h]; rfl
      exact unframeB_lt hu
    q :: readLocsB arr k
  | none => []
termination_by arr.size - i

theorem readLocsB_eq (arr : ByteArray) (i : Nat) :
    (readLocsB arr i).map (fun q => arr.extract q.1 (q.1 + q.2)) = (readFramesB arr i).1 := by
  rw [readLocsB, readFramesB]
  have hu := unframeB_loc arr i
  split
  · rename_i q k h
    rw [h] at hu
    simp only [Option.map_some] at hu
    split
    · rename_i p k' h'
      rw [hu] at h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      have : i < k ∧ k ≤ arr.size := unframeB_lt hu
      simp only [List.map_cons]
      rw [readLocsB_eq arr k]
    · rename_i h'
      rw [hu] at h'; cases h'
  · rename_i h
    rw [h] at hu
    simp only [Option.map_none] at hu
    split
    · rename_i p k' h'; rw [hu] at h'; cases h'
    · rfl
termination_by arr.size - i
decreasing_by
  all_goals (have := unframeB_lt (by assumption); omega)

/-- Each object frame's hash and payload position, in file order. -/
def objLocs (ob : ByteArray) : List (Cli.Hash × Nat × Nat) :=
  (readLocsB ob 0).map fun q => (objHashB (ob.extract q.1 (q.1 + q.2)), q.1, q.2)

/-- The decoded object at a payload position. -/
def objAt (ob : ByteArray) (j n : Nat) : Option CObj := cobjC.decode (ob.extract j (j + n)).toList

/-- The index, from the frames' hashes `L`. -/
def ixWith (ob : ByteArray) (L : List (Cli.Hash × Nat × Nat)) (rs : List (Record Cli.Hash)) :
    List (ChangeId × Nat × Nat) :=
  rs.filterMap fun r => match r with
    | .submit h => (L.find? (·.1 == h)).bind fun x =>
        (objAt ob x.2.1 x.2.2).map fun o => (o.id, x.2.1, x.2.2)
    | .land _ => none

/-- **The index**: for each `submit` record, the change's id and its object's position
(the frames are hashed once). -/
def ixOf (ob : ByteArray) (rs : List (Record Cli.Hash)) : List (ChangeId × Nat × Nat) :=
  ixWith ob (objLocs ob) rs

/-- **One change, read through the index**: one frame decoded. -/
def changeAt (ob : ByteArray) (ix : List (ChangeId × Nat × Nat)) (i : ChangeId) : Option CObj :=
  (ix.find? (·.1 == i)).bind fun x => objAt ob x.2.1 x.2.2

theorem find_objLocs (ob : ByteArray) (h : Cli.Hash) :
    ((objLocs ob).find? (·.1 == h)).bind (fun x => objAt ob x.2.1 x.2.2) =
      (((readFrames ob.toList).1).find? (fun b => objHash b = h)).bind cobjC.decode := by
  have e : (readFrames ob.toList).1 =
      (readLocsB ob 0).map (fun q => (ob.extract q.1 (q.1 + q.2)).toList) := by
    have h1 := (readFramesB_eq ob 0 (Nat.zero_le _)).1
    rw [List.drop_zero] at h1
    rw [← h1, ← readLocsB_eq, List.map_map]
    rfl
  rw [e]
  unfold objLocs
  rw [List.find?_map, List.find?_map]
  have hp : ((fun x : Cli.Hash × Nat × Nat => x.1 == h) ∘ fun q : Nat × Nat =>
      (objHashB (ob.extract q.1 (q.1 + q.2)), q.1, q.2)) =
      ((fun b => decide (objHash b = h)) ∘ fun q : Nat × Nat => (ob.extract q.1 (q.1 + q.2)).toList) := by
    funext q
    simp only [Function.comp, objHashB_eq]
    rw [Bool.eq_iff_iff]
    simp
  rw [hp]
  cases (readLocsB ob 0).find? ((fun b => decide (objHash b = h)) ∘ fun q : Nat × Nat =>
      (ob.extract q.1 (q.1 + q.2)).toList) <;> rfl

theorem find_filterMap_ix (ob : ByteArray) (i : ChangeId) :
    ∀ rs : List (Record Cli.Hash),
      ((ixOf ob rs).find? (·.1 == i)).bind (fun x => objAt ob x.2.1 x.2.2) =
        (rs.filterMap fun r => match r with
          | .submit h => ((objLocs ob).find? (·.1 == h)).bind fun x => objAt ob x.2.1 x.2.2
          | .land _ => none).find? (·.id == i)
  | [] => rfl
  | r :: rs => by
    have ih := find_filterMap_ix ob i rs
    unfold ixOf ixWith at ih ⊢
    cases r with
    | land c => simpa only [List.filterMap_cons] using ih
    | submit h =>
      simp only [List.filterMap_cons]
      cases hl : (objLocs ob).find? (·.1 == h) with
      | none => simpa using ih
      | some x =>
        simp only [Option.bind_some]
        cases ho : objAt ob x.2.1 x.2.2 with
        | none => simpa using ih
        | some o =>
          simp only [Option.map_some, List.find?_cons]
          by_cases e : o.id = i
          · simp [e, ho]
          · have e' : (o.id == i) = false := by simp [e]
            simp only [e', ih]

/-- **Reading through the index is `changesSpec` of the files.** -/
theorem changeAt_ixOf (ob : ByteArray) (rs : List (Record Cli.Hash)) (i : ChangeId) :
    changeAt ob (ixOf ob rs) i = changesSpec (readFrames ob.toList).1 rs i := by
  unfold changeAt changesSpec
  rw [find_filterMap_ix]
  congr 2
  funext r
  cases r with
  | submit h => exact find_objLocs ob h
  | land _ => rfl

/-- **C27 S2 read: one change through the index is the loaded state's.** -/
theorem changeAt_eq {ob lb : ByteArray} {st : FState} (h : FState.loadB ob lb = .ok st) (i : ChangeId) :
    changeAt ob (ixOf ob ((readRecords Codec.bytes lb.toList).1.getD [])) i = st.changes[i]? := by
  rw [loadB_eq] at h
  rw [changes_load h i, changeAt_ixOf]

end Mochi.Disk
