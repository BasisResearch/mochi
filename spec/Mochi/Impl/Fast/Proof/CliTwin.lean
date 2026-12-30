import Mochi.Impl.Fast.Proof.CliIOF
import Mochi.Impl.Fast.Proof.Settle

/-!
# Twin repositories

`TwinInv fd rd`: the fast files load to a fast store, the proved files to a
state built by `mochi`, and the two are related (`Inv`, `SRel`, the same line
texts). Every command keeps it and prints the same on both sides.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli
open Mochi.Impl.SnapBuild (sTops baseOf)

theorem srel_init : FState.SRel default EStore.init where
  store := rfl
  main := rfl
  head p := by
    show RC.empty p = _
    rw [PMapF.get, show (default : FState).head = ∅ from rfl, Std.HashMap.getD_empty]
    exact (FState.absRC_empty' _ p).symm
  snap i p := by
    show RC.empty p = _
    rw [FState.snapAt, show (default : FState).snaps = ∅ from rfl, Std.HashMap.getD_empty, PMapF.get,
      Std.HashMap.getD_empty]
    exact (FState.absRC_empty' _ p).symm

/-- The twin repositories' files load to related stores. -/
def TwinInv (fd rd : Disk) : Prop :=
  ∃ fst cs, FState.load fd.objs fd.log = .ok fst ∧ Cli.load rd.objs rd.log = .ok cs ∧ Built cs ∧
    fst.Inv ∧ fst.SRel cs.store ∧ ∀ x, cs.texts.lookup x = fst.texts[x]?.map (·.toList)

theorem init_disk (d : Disk) : d.performAll (Fast.run .init d.objs d.log []) = { objs := [], log := [] } := by
  simp [Fast.run, Disk.performAll, Disk.perform, say, objFile_ne_logFile]

theorem twinInv_init (fd rd : Disk) :
    TwinInv (fd.performAll (Fast.run .init fd.objs fd.log [])) (rd.performAll (Cli.run .init rd.objs rd.log [])) := by
  refine ⟨default, State.empty, ?_, load_init rd, .empty, FState.inv_empty, srel_init, fun x => ?_⟩
  · rw [init_disk]
    exact FState.load_of (ps := []) (rs := []) readFrames_nil rfl
      (by have := readRecords_write Codec.bytes ([] : List (Record Hash)); exact this) rfl
  · show ([] : List (Nat × Bytes)).lookup x = ((∅ : Std.HashMap Nat ByteArray)[x]?).map (·.toList)
    simp

/-! ## Quiet commands -/

theorem fshowView_quiet (v : FView) (p : Option String) : ∀ a ∈ FState.showView v p, a.quiet = true := by
  intro a ha
  unfold FState.showView at ha
  simp only at ha
  split at ha
  · simp_all [Action.quiet]
  · split at ha
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      split <;> rfl
    · split at ha
      · simp_all [Action.quiet]
      · split at ha <;> simp_all [Action.quiet]

theorem fshowLog_quiet (st : FState) : ∀ a ∈ st.showLog, a.quiet = true := by
  intro a ha
  unfold FState.showLog at ha
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 ha
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 hi
  rfl

theorem showView_texts (g : Path → RC) (t₁ t₂ : List (Nat × Bytes)) (h : ∀ x, t₁.lookup x = t₂.lookup x)
    (q : Option String) : Cli.showView ⟨g, t₁⟩ q = Cli.showView ⟨g, t₂⟩ q := by
  have hfl : ∀ f, fileLines ⟨g, t₁⟩ f = fileLines ⟨g, t₂⟩ f := by
    intro f; unfold fileLines; simp only [h]
  unfold Cli.showView
  simp only [hfl]

namespace FState

variable {st : FState} (I : st.Inv)
include I

theorem Inv.showLog_eq {cs : Cli.State} (hr : st.SRel cs.store) : st.showLog = Cli.showLog cs := by
  unfold FState.showLog Cli.showLog
  rw [hr.main]
  refine filterMap_congr' fun i hi => ?_
  obtain ⟨o, ho⟩ := get_of_contains (I.mainReg i hi)
  rw [ho, I.find_some hr ho]
  simp only [Option.map_some, Option.some.injEq]
  have hlen : (st.expandChange o).edits.length = o.edits.length := expandEdits_length o _ [] o.edits
  rw [hlen]
  rfl

theorem Inv.showHead_eq {cs : Cli.State} (hr : st.SRel cs.store) (htx : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    (q : Option String) : FState.showView st.headView q = Cli.showView cs.headView q := by
  rw [I.showView_eq rfl (fun f => I.head_fok (fileKey f)) q]
  have hg : (st.absView st.headView).get = cs.store.head.get := funext fun p => (hr.head p).symm
  show Cli.showView ⟨(st.absView st.headView).get, st.texts.toList.map BA.entL⟩ q = Cli.showView ⟨cs.store.head.get, cs.texts⟩ q
  rw [hg]
  exact showView_texts _ _ _ (fun x => by rw [toList_lookupL, htx]) q

theorem Inv.showChange_eq {cs : Cli.State} (hr : st.SRel cs.store) (htx : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList))
    (i : ChangeId) (q : Option String) :
    FState.showView (st.changeView i) q = Cli.showView (cs.changeView i) q := by
  rw [I.showView_eq rfl (fun f => I.snap_fok i (fileKey f)) q]
  have hg : (st.absView (st.changeView i)).get = cs.store.snapAt i := funext fun p => (hr.snap i p).symm
  show Cli.showView ⟨(st.absView (st.changeView i)).get, st.texts.toList.map BA.entL⟩ q =
    Cli.showView ⟨cs.store.snapAt i, cs.texts⟩ q
  rw [hg]
  exact showView_texts _ _ _ (fun x => by rw [toList_lookupL, htx]) q

end FState

namespace FState

variable {st : FState} (I : st.Inv)
include I

theorem Inv.frontier_ref {cs : Cli.State} (hr : st.SRel cs.store) : cs.frontier = st.frontier := by
  unfold Cli.State.frontier FState.frontier
  simp only [← Array.foldl_toList]
  rw [hr.main]
  apply List.filter_congr
  intro i hi
  congr 1
  apply Bool.eq_iff_iff.2
  rw [hs_depd]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, false_or, List.any_eq_true,
    List.contains_iff_mem, Repo.landed, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, hcm⟩, hic⟩
    rw [hr.main] at hcm
    rw [hr.store] at hc
    obtain ⟨j, hj, hjc⟩ := List.mem_filterMap.1 hc
    obtain ⟨oj, hoj, rfl⟩ := Option.map_eq_some_iff.1 hjc
    have hid : (st.expandChange oj).id = j := I.chgId j oj hoj
    refine ⟨j, hid ▸ hcm, ?_⟩
    rw [hoj]; exact hic
  · rintro ⟨j, hj, hij⟩
    obtain ⟨oj, hoj⟩ := get_of_contains (I.mainReg j hj)
    rw [hoj] at hij
    refine ⟨st.expandChange oj, ⟨?_, ?_⟩, hij⟩
    · rw [hr.store]; exact List.mem_filterMap.2 ⟨j, I.mem_storeOrder hoj, by rw [hoj]; rfl⟩
    · rw [hr.main, show (st.expandChange oj).id = j from I.chgId j oj hoj]; exact hj

end FState

theorem foldr_insert_get {β : Type} (L : List (Nat × β)) (m : Std.HashMap Nat β) (x : Nat) :
    (L.foldr (fun (i, b) m => m.insert i b) m)[x]? = (L.lookup x).or m[x]? := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨i, b⟩ := p
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, List.lookup_cons]
    by_cases h : i = x
    · subst h; simp
    · have : (x == i) = false := by simp [Ne.symm h]
      simp [h, this, ih]

theorem or_map_toList (a b : Option ByteArray) :
    (a.map (·.toList)).or (b.map (·.toList)) = (a.or b).map (·.toList) := by
  cases a <;> rfl

theorem lookup_append (L M : List (Nat × Bytes)) (x : Nat) : (L ++ M).lookup x = (L.lookup x).or (M.lookup x) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨i, b⟩ := p
    rw [List.cons_append, List.lookup_cons, List.lookup_cons]
    split <;> simp [ih]

/-! ## `mochi snapshot`, computed -/

section
variable (W : Workspace) (ag it : String) (rs : List (List String))

theorem fdoSnap_none (st : FState) {h : Hash} {objs : FObjs} {st1 st2 : FState}
    (hput : FObjs.putObj cobjC (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rs) st.objs = some (h, objs))
    (hsub : st.submit (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rs) = some st1)
    (hland : st1.land st.nextChange = some st2) :
    st.doSnapshot W none ag it rs = .ok ({ ({ st2 with objs := objs } : FState) with log := st.log ++ ([.submit h] ++ [.land st.nextChange]) },
      [.append objFile (frame (cobjC.enc (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rs))),
       .append logFile (writeRecords Codec.bytes ([.submit h] ++ [.land st.nextChange])),
       say (toString "change " ++ toString st.nextChange ++ toString " landed" ++ toString "\n")]) := by
  unfold FState.doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_some, FState.land_objs, hland]

theorem fdoSnap_none_col (st : FState)
    (hput : FObjs.putObj cobjC (st.headView.snapshot W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rs) st.objs = none) :
    st.doSnapshot W none ag it rs = .error "hash collision" := by
  unfold FState.doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]; rfl

theorem fdoSnap_some (st : FState) (i : ChangeId) (hi : st.mainSet.contains i = true) {h : Hash}
    {objs : FObjs} {st1 : FState}
    (hput : FObjs.putObj cobjC ((st.changeView i).snapshot W st.nextChange [i] ⟨ag, it⟩ st.nextId rs) st.objs = some (h, objs))
    (hsub : st.submit ((st.changeView i).snapshot W st.nextChange [i] ⟨ag, it⟩ st.nextId rs) = some st1) :
    st.doSnapshot W (some i) ag it rs = .ok ({ ({ st1 with objs := objs } : FState) with log := st.log ++ ([.submit h] ++ []) },
      [.append objFile (frame (cobjC.enc ((st.changeView i).snapshot W st.nextChange [i] ⟨ag, it⟩ st.nextId rs))),
       .append logFile (writeRecords Codec.bytes ([.submit h] ++ [])),
       say (toString "change " ++ toString st.nextChange ++ toString " submitted" ++ toString "\n")]) := by
  unfold FState.doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_some]

theorem fdoSnap_some_col (st : FState) (i : ChangeId) (hi : st.mainSet.contains i = true)
    (hput : FObjs.putObj cobjC ((st.changeView i).snapshot W st.nextChange [i] ⟨ag, it⟩ st.nextId rs) st.objs = none) :
    st.doSnapshot W (some i) ag it rs = .error "hash collision" := by
  unfold FState.doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte]
  rw [hput]; rfl

theorem fdoSnap_some_not (st : FState) (i : ChangeId) (hi : st.mainSet.contains i = false) :
    st.doSnapshot W (some i) ag it rs = .error s!"change {i} has not landed" := by
  unfold FState.doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, hi, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem rdoSnap_none (cs : State) {h : Hash} {objs : ObjStore Hash} {s1 s2 : EStore}
    (hput : ObjStore.putObj objHash changeObjC (snapshot cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs) cs.objs = some (h, objs))
    (hsub : cs.store.submit (snapshot cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs).change = some s1)
    (hland : s1.land cs.nextChange = some s2) :
    doSnapshot cs W none ag it rs = .ok (⟨objs, cs.log ++ ([.submit h] ++ [.land cs.nextChange]), s2,
        (snapshot cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs).texts ++ cs.texts⟩,
      [.append objFile (frame (changeObjC.enc (snapshot cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs))),
       .append logFile (writeRecords Codec.bytes ([.submit h] ++ [.land cs.nextChange])),
       say (toString "change " ++ toString cs.nextChange ++ toString " landed" ++ toString "\n")]) := by
  unfold doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]
  simp only [hsub, hland]

theorem rdoSnap_none_col (cs : State)
    (hput : ObjStore.putObj objHash changeObjC (snapshot cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs) cs.objs = none) :
    doSnapshot cs W none ag it rs = .error "hash collision" := by
  unfold doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]; rfl

theorem rdoSnap_some (cs : State) (i : ChangeId) (hi : i ∈ cs.store.repo.main) {h : Hash}
    {objs : ObjStore Hash} {s1 : EStore}
    (hput : ObjStore.putObj objHash changeObjC (snapshot (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs) cs.objs = some (h, objs))
    (hsub : cs.store.submit (snapshot (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs).change = some s1) :
    doSnapshot cs W (some i) ag it rs = .ok (⟨objs, cs.log ++ ([.submit h] ++ []), s1,
        (snapshot (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs).texts ++ cs.texts⟩,
      [.append objFile (frame (changeObjC.enc (snapshot (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs))),
       .append logFile (writeRecords Codec.bytes ([.submit h] ++ [])),
       say (toString "change " ++ toString cs.nextChange ++ toString " submitted" ++ toString "\n")]) := by
  unfold doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
  rw [hput]
  simp only [hsub]

theorem rdoSnap_some_col (cs : State) (i : ChangeId) (hi : i ∈ cs.store.repo.main)
    (hput : ObjStore.putObj objHash changeObjC (snapshot (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs) cs.objs = none) :
    doSnapshot cs W (some i) ag it rs = .error "hash collision" := by
  unfold doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte]
  rw [hput]; rfl

theorem rdoSnap_some_not (cs : State) (i : ChangeId) (hi : i ∉ cs.store.repo.main) :
    doSnapshot cs W (some i) ag it rs = .error s!"change {i} has not landed" := by
  unfold doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte]
  rfl
/-! ### The same eight, for a landing that also sets modes (C31-R-modes-fold).

A mirrored lemma MUST name the folded object in its conclusion too: pointing `snapStepFolded`
at the plain `fdoSnap_none_col` asked `isDefEq` to equate `snapshot ..` with `snapshotM .. ms`
and ground for ever (handoff S16). -/

theorem fdoSnapM_none (st : FState) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) {h : Hash} {objs : FObjs} {st1 st2 : FState}
    (hput : FObjs.putObj cobjC (st.headView.snapshotM W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rs ms) st.objs = some (h, objs))
    (hsub : st.submit (st.headView.snapshotM W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rs ms) = some st1)
    (hland : st1.land st.nextChange = some st2) :
    st.doSnapshotFolded W none ag it rs ms = .ok ({ ({ st2 with objs := objs } : FState) with log := st.log ++ ([.submit h] ++ [.land st.nextChange]) },
      [.append objFile (frame (cobjC.enc (st.headView.snapshotM W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rs ms))),
       .append logFile (writeRecords Codec.bytes ([.submit h] ++ [.land st.nextChange])),
       say (toString "change " ++ toString st.nextChange ++ toString " landed" ++ toString "\n")]) := by
  unfold FState.doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_some, FState.land_objs, hland]

theorem fdoSnapM_none_col (st : FState) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) 
    (hput : FObjs.putObj cobjC (st.headView.snapshotM W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rs ms) st.objs = none) :
    st.doSnapshotFolded W none ag it rs ms = .error "hash collision" := by
  unfold FState.doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]; rfl

theorem fdoSnapM_some (st : FState) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (i : ChangeId) (hi : st.mainSet.contains i = true) {h : Hash}
    {objs : FObjs} {st1 : FState}
    (hput : FObjs.putObj cobjC ((st.changeView i).snapshotM W st.nextChange [i] ⟨ag, it⟩ st.nextId rs ms) st.objs = some (h, objs))
    (hsub : st.submit ((st.changeView i).snapshotM W st.nextChange [i] ⟨ag, it⟩ st.nextId rs ms) = some st1) :
    st.doSnapshotFolded W (some i) ag it rs ms = .ok ({ ({ st1 with objs := objs } : FState) with log := st.log ++ ([.submit h] ++ []) },
      [.append objFile (frame (cobjC.enc ((st.changeView i).snapshotM W st.nextChange [i] ⟨ag, it⟩ st.nextId rs ms))),
       .append logFile (writeRecords Codec.bytes ([.submit h] ++ [])),
       say (toString "change " ++ toString st.nextChange ++ toString " submitted" ++ toString "\n")]) := by
  unfold FState.doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_some]

theorem fdoSnapM_some_col (st : FState) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (i : ChangeId) (hi : st.mainSet.contains i = true)
    (hput : FObjs.putObj cobjC ((st.changeView i).snapshotM W st.nextChange [i] ⟨ag, it⟩ st.nextId rs ms) st.objs = none) :
    st.doSnapshotFolded W (some i) ag it rs ms = .error "hash collision" := by
  unfold FState.doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte]
  rw [hput]; rfl

theorem fdoSnapM_some_not (st : FState) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (i : ChangeId) (hi : st.mainSet.contains i = false) :
    st.doSnapshotFolded W (some i) ag it rs ms = .error s!"change {i} has not landed" := by
  unfold FState.doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, hi, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem rdoSnapM_none (cs : State) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) {h : Hash} {objs : ObjStore Hash} {s1 s2 : EStore}
    (hput : ObjStore.putObj objHash changeObjC (snapshotM cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs ms) cs.objs = some (h, objs))
    (hsub : cs.store.submit (snapshotM cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs ms).change = some s1)
    (hland : s1.land cs.nextChange = some s2) :
    doSnapshotFolded cs W none ag it rs ms = .ok (⟨objs, cs.log ++ ([.submit h] ++ [.land cs.nextChange]), s2,
        (snapshotM cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs ms).texts ++ cs.texts⟩,
      [.append objFile (frame (changeObjC.enc (snapshotM cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs ms))),
       .append logFile (writeRecords Codec.bytes ([.submit h] ++ [.land cs.nextChange])),
       say (toString "change " ++ toString cs.nextChange ++ toString " landed" ++ toString "\n")]) := by
  unfold doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]
  simp only [hsub, hland]

theorem rdoSnapM_none_col (cs : State) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (hput : ObjStore.putObj objHash changeObjC (snapshotM cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs ms) cs.objs = none) :
    doSnapshotFolded cs W none ag it rs ms = .error "hash collision" := by
  unfold doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, Option.isNone_none, ↓reduceIte]
  rw [hput]; rfl

theorem rdoSnapM_some (cs : State) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (i : ChangeId) (hi : i ∈ cs.store.repo.main) {h : Hash}
    {objs : ObjStore Hash} {s1 : EStore}
    (hput : ObjStore.putObj objHash changeObjC (snapshotM (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs ms) cs.objs = some (h, objs))
    (hsub : cs.store.submit (snapshotM (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs ms).change = some s1) :
    doSnapshotFolded cs W (some i) ag it rs ms = .ok (⟨objs, cs.log ++ ([.submit h] ++ []), s1,
        (snapshotM (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs ms).texts ++ cs.texts⟩,
      [.append objFile (frame (changeObjC.enc (snapshotM (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs ms))),
       .append logFile (writeRecords Codec.bytes ([.submit h] ++ [])),
       say (toString "change " ++ toString cs.nextChange ++ toString " submitted" ++ toString "\n")]) := by
  unfold doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
  rw [hput]
  simp only [hsub]

theorem rdoSnapM_some_col (cs : State) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (i : ChangeId) (hi : i ∈ cs.store.repo.main)
    (hput : ObjStore.putObj objHash changeObjC (snapshotM (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs ms) cs.objs = none) :
    doSnapshotFolded cs W (some i) ag it rs ms = .error "hash collision" := by
  unfold doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte]
  rw [hput]; rfl

theorem rdoSnapM_some_not (cs : State) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (i : ChangeId) (hi : i ∉ cs.store.repo.main) :
    doSnapshotFolded cs W (some i) ag it rs ms = .error s!"change {i} has not landed" := by
  unfold doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte]
  rfl

end

/-- `mochi snapshot` on twin repositories. -/
theorem snapStep {fd rd : Disk} {fst : FState} {cs : State}
    (hl : FState.load fd.objs fd.log = .ok fst) (hlr : Cli.load rd.objs rd.log = .ok cs) (hb : Built cs)
    (I : fst.Inv) (hr : fst.SRel cs.store) (htx : ∀ x, cs.texts.lookup x = fst.texts[x]?.map (·.toList))
    {W : Workspace} (hW : W.WF) (on : Option ChangeId) (ag it : String) (rs : List (List String))
    (hf : fst.doSnapshot W on ag it rs ≠ .error "hash collision")
    (hrr : doSnapshot cs W on ag it rs ≠ .error "hash collision") :
    (∃ e, fst.doSnapshot W on ag it rs = .error e ∧ doSnapshot cs W on ag it rs = .error e) ∨
    (∃ fst' cs' af ar m, fst.doSnapshot W on ag it rs = .ok (fst', af) ∧ doSnapshot cs W on ag it rs = .ok (cs', ar) ∧
      (∃ x y, af = [.append objFile x, .append logFile y, say m]) ∧
      (∃ x y, ar = [.append objFile x, .append logFile y, say m]) ∧
      TwinInv (fd.performAll af) (rd.performAll ar)) := by
  have hnc : cs.nextChange = fst.nextChange := by unfold State.nextChange; exact I.nextChange_ref hr
  have hni : cs.nextId = fst.nextId := by rw [BuiltBase.nextId_eq]; exact I.nextId_ref hr
  have hfr : cs.frontier = fst.frontier := I.frontier_ref hr
  have hcont : ∀ (o : CObj), o.id = fst.nextChange → fst.changes.contains o.id = false := by
    intro o ho
    cases hc : fst.changes.contains o.id with
    | false => rfl
    | true => exact absurd (I.chg_lt hc) (by rw [ho]; exact Nat.lt_irrefl _)
  have hrun := built_run hb
  have hdisk : ∀ (x y : Bytes) (m : String), Disk.performAll fd [.append objFile x, .append logFile y, say m] =
      { objs := fd.objs ++ x, log := fd.log ++ y } := fun x y m => performAll_snap fd x y m
  cases on with
  | none =>
    have hv : (fst.headView = fst.headView ∧ cs.headView = cs.headView ∧ fst.frontier = fst.frontier) ∨
        (∃ i ∈ fst.main.toList, fst.headView = fst.changeView i ∧ cs.headView = cs.changeView i ∧
          fst.frontier = [i]) := .inl ⟨rfl, rfl, rfl⟩
    obtain ⟨hfresh, hnd⟩ := snap_fresh I hr rfl htx W ⟨ag, it⟩ rs _ _ _ hv
    have hdeps : ∀ d ∈ (fst.headView.snapshot W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs).deps,
        fst.changes.contains d = true := fun d hd => I.mainReg d ((FState.mem_frontier fst d).1 hd).1
    obtain ⟨st1, hsub⟩ := FState.submit_some
      (hcont (fst.headView.snapshot W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs) rfl)
    have F := submit_facts hsub
    obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core I hr hfresh hnd hdeps hsub
    have hexp := sim_snapshot_core I hr hb rfl htx W ⟨ag, it⟩ rs _ _ _ hv hsub
    have hchg : st1.expandChange (fst.headView.snapshot W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs) =
        (snapshot cs.headView W cs.nextChange fst.frontier ⟨ag, it⟩ cs.nextId rs).change := by
      rw [← hexp]; rfl
    rw [hchg, ← hfr] at hs1
    have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
    have hc1 := F.chg_new
    have hnm : st1.mainSet.contains fst.nextChange = false := by
      rw [F.mainSet]
      cases h : fst.mainSet.contains fst.nextChange with
      | false => rfl
      | true => exact absurd (I.chg_lt (I.mainReg _ ((I.mainSet _).1 h))) (Nat.lt_irrefl _)
    obtain ⟨st2, hland⟩ := FState.land_some hc1 hnm (fun d hd => by
      rw [F.mainSet]; exact (I.mainSet d).2 ((FState.mem_frontier fst d).1 hd).1)
    have hland' : st1.land fst.nextChange = some st2 := hland
    obtain ⟨I2, s2, hs2, hr2⟩ := FState.sim_land_core I1 hr1 hrun1 hland
    rw [show (fst.headView.snapshot W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs).id = fst.nextChange
      from rfl, ← hnc] at hs2
    cases hput : FObjs.putObj cobjC
        (fst.headView.snapshot W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs) fst.objs with
    | none => exact absurd (fdoSnap_none_col W ag it rs fst hput) hf
    | some p =>
      obtain ⟨h, objs⟩ := p
      cases hputr : ObjStore.putObj objHash changeObjC
          (snapshot cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs) cs.objs with
      | none => exact absurd (rdoSnap_none_col W ag it rs cs hputr) hrr
      | some q =>
        obtain ⟨h', objs'⟩ := q
        have feq := fdoSnap_none W ag it rs fst hput hsub hland'
        have req := rdoSnap_none W ag it rs cs hputr hs1 hs2
        right
        refine ⟨_, _, _, _, _, feq, req, ⟨_, _, rfl⟩, ⟨_, _, by rw [hnc]⟩, ?_⟩
        -- the files after
        have hrep : ([Record.submit h] ++ [Record.land fst.nextChange]).foldlM FState.replay
            ({ fst with objs := objs } : FState) =
            .ok ({ ({ st2 with objs := objs } : FState) with
              log := fst.log ++ [Record.submit h] ++ [Record.land fst.nextChange] }) := by
          simp only [List.singleton_append, List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
            Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
            Option.map_some, FState.land_ol, hland']
        refine ⟨_, _, ?_, load_snapshot hlr req, Built.snapshotPlain hb hW req,
          I2.with_ol objs (fst.log ++ [Record.submit h] ++ [Record.land fst.nextChange]),
          hr2.with_ol objs (fst.log ++ [Record.submit h] ++ [Record.land fst.nextChange]), fun x => ?_⟩
        · rw [hdisk]
          exact FState.load_extend hl hput hrep
        · obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hland
          show (List.lookup x ((snapshot cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs).texts ++
            cs.texts)) = st1.texts[x]?.map (·.toList)
          rw [hfr, lookup_append, ← hexp, F.texts, foldr_insert_get, htx]
          show (List.lookup x (List.map BA.entL _)).or _ = _
          rw [lookup_map_entL, or_map_toList]
  | some i =>
    by_cases hi : fst.mainSet.contains i = true
    · have him : i ∈ fst.main.toList := (I.mainSet i).1 hi
      have him' : i ∈ cs.store.repo.main := by rw [hr.main]; exact him
      have hv : (fst.changeView i = fst.headView ∧ cs.changeView i = cs.headView ∧ [i] = fst.frontier) ∨
          (∃ j ∈ fst.main.toList, fst.changeView i = fst.changeView j ∧ cs.changeView i = cs.changeView j ∧
            [i] = [j]) := .inr ⟨i, him, rfl, rfl, rfl⟩
      obtain ⟨hfresh, hnd⟩ := snap_fresh I hr rfl htx W ⟨ag, it⟩ rs _ _ _ hv
      have hdeps : ∀ d ∈ ((fst.changeView i).snapshot W fst.nextChange [i] ⟨ag, it⟩ fst.nextId rs).deps,
          fst.changes.contains d = true := fun d hd => by
        have : d = i := List.mem_singleton.1 hd
        subst this; exact I.mainReg d him
      obtain ⟨st1, hsub⟩ := FState.submit_some
        (hcont ((fst.changeView i).snapshot W fst.nextChange [i] ⟨ag, it⟩ fst.nextId rs) rfl)
      have F := submit_facts hsub
      obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core I hr hfresh hnd hdeps hsub
      have hexp := sim_snapshot_core I hr hb rfl htx W ⟨ag, it⟩ rs _ _ _ hv hsub
      have hchg : st1.expandChange ((fst.changeView i).snapshot W fst.nextChange [i] ⟨ag, it⟩ fst.nextId rs) =
          (snapshot (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs).change := by
        rw [← hexp]; rfl
      rw [hchg] at hs1
      cases hput : FObjs.putObj cobjC
          ((fst.changeView i).snapshot W fst.nextChange [i] ⟨ag, it⟩ fst.nextId rs) fst.objs with
      | none => exact absurd (fdoSnap_some_col W ag it rs fst i hi hput) hf
      | some p =>
        obtain ⟨h, objs⟩ := p
        cases hputr : ObjStore.putObj objHash changeObjC
            (snapshot (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs) cs.objs with
        | none => exact absurd (rdoSnap_some_col W ag it rs cs i him' hputr) hrr
        | some q =>
          obtain ⟨h', objs'⟩ := q
          have feq := fdoSnap_some W ag it rs fst i hi hput hsub
          have req := rdoSnap_some W ag it rs cs i him' hputr hs1
          right
          refine ⟨_, _, _, _, _, feq, req, ⟨_, _, rfl⟩, ⟨_, _, by rw [hnc]⟩, ?_⟩
          have hrep : ([Record.submit h] ++ []).foldlM FState.replay ({ fst with objs := objs } : FState) =
              .ok ({ ({ st1 with objs := objs } : FState) with log := fst.log ++ [Record.submit h] }) := by
            simp only [List.append_nil, List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
              Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
              Option.map_some]
          refine ⟨_, _, ?_, load_snapshot hlr req, Built.snapshotPlain hb hW req,
            I1.with_ol objs (fst.log ++ [Record.submit h]),
            hr1.with_ol objs (fst.log ++ [Record.submit h]), fun x => ?_⟩
          · rw [hdisk]
            exact FState.load_extend hl hput hrep
          · show (List.lookup x ((snapshot (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs).texts ++
              cs.texts)) = st1.texts[x]?.map (·.toList)
            rw [lookup_append, ← hexp, F.texts, foldr_insert_get, htx]
            show (List.lookup x (List.map BA.entL _)).or _ = _
            rw [lookup_map_entL, or_map_toList]
    · have hi' : fst.mainSet.contains i = false := by simpa using hi
      have hni' : i ∉ cs.store.repo.main := by rw [hr.main, ← I.mainSet]; simpa using hi
      exact .inl ⟨_, fdoSnap_some_not W ag it rs fst i hi', rdoSnap_some_not W ag it rs cs i hni'⟩

/-! ## `mochi merge-heads`, computed -/
/-- `snapStep` for a landing that also sets modes (C31-R-modes-fold): the same twin step for
`doSnapshotFolded`, resting on `sim_snapshotM_core` and `snap_freshM`. -/
theorem snapStepFolded {fd rd : Disk} {fst : FState} {cs : State}
    (hl : FState.load fd.objs fd.log = .ok fst) (hlr : Cli.load rd.objs rd.log = .ok cs) (hb : Built cs)
    (I : fst.Inv) (hr : fst.SRel cs.store) (htx : ∀ x, cs.texts.lookup x = fst.texts[x]?.map (·.toList))
    {W : Workspace} (hW : W.WF) (on : Option ChangeId) (ag it : String) (rs : List (List String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (hf : fst.doSnapshotFolded W on ag it rs ms ≠ .error "hash collision")
    (hrr : doSnapshotFolded cs W on ag it rs ms ≠ .error "hash collision") :
    (∃ e, fst.doSnapshotFolded W on ag it rs ms = .error e ∧ doSnapshotFolded cs W on ag it rs ms = .error e) ∨
    (∃ fst' cs' af ar m, fst.doSnapshotFolded W on ag it rs ms = .ok (fst', af) ∧ doSnapshotFolded cs W on ag it rs ms = .ok (cs', ar) ∧
      (∃ x y, af = [.append objFile x, .append logFile y, say m]) ∧
      (∃ x y, ar = [.append objFile x, .append logFile y, say m]) ∧
      TwinInv (fd.performAll af) (rd.performAll ar)) := by
  have hnc : cs.nextChange = fst.nextChange := by unfold State.nextChange; exact I.nextChange_ref hr
  have hni : cs.nextId = fst.nextId := by rw [BuiltBase.nextId_eq]; exact I.nextId_ref hr
  have hfr : cs.frontier = fst.frontier := I.frontier_ref hr
  have hcont : ∀ (o : CObj), o.id = fst.nextChange → fst.changes.contains o.id = false := by
    intro o ho
    cases hc : fst.changes.contains o.id with
    | false => rfl
    | true => exact absurd (I.chg_lt hc) (by rw [ho]; exact Nat.lt_irrefl _)
  have hrun := built_run hb
  have hdisk : ∀ (x y : Bytes) (m : String), Disk.performAll fd [.append objFile x, .append logFile y, say m] =
      { objs := fd.objs ++ x, log := fd.log ++ y } := fun x y m => performAll_snap fd x y m
  cases on with
  | none =>
    have hv : (fst.headView = fst.headView ∧ cs.headView = cs.headView ∧ fst.frontier = fst.frontier) ∨
        (∃ i ∈ fst.main.toList, fst.headView = fst.changeView i ∧ cs.headView = cs.changeView i ∧
          fst.frontier = [i]) := .inl ⟨rfl, rfl, rfl⟩
    obtain ⟨hfresh, hnd⟩ := snap_freshM I hr rfl htx W ⟨ag, it⟩ rs _ _ _ hv ms
    have hdeps : ∀ d ∈ (fst.headView.snapshotM W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs ms).deps,
        fst.changes.contains d = true := fun d hd => I.mainReg d ((FState.mem_frontier fst d).1 hd).1
    obtain ⟨st1, hsub⟩ := FState.submit_some
      (hcont (fst.headView.snapshotM W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs ms) rfl)
    have F := submit_facts hsub
    obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core I hr hfresh hnd hdeps hsub
    have hexp := sim_snapshotM_core I hr hb rfl htx W ⟨ag, it⟩ rs _ _ _ hv ms hsub
    have hchg : st1.expandChange (fst.headView.snapshotM W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs ms) =
        (snapshotM cs.headView W cs.nextChange fst.frontier ⟨ag, it⟩ cs.nextId rs ms).change := by
      rw [← hexp]; rfl
    rw [hchg, ← hfr] at hs1
    have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
    have hc1 := F.chg_new
    have hnm : st1.mainSet.contains fst.nextChange = false := by
      rw [F.mainSet]
      cases h : fst.mainSet.contains fst.nextChange with
      | false => rfl
      | true => exact absurd (I.chg_lt (I.mainReg _ ((I.mainSet _).1 h))) (Nat.lt_irrefl _)
    obtain ⟨st2, hland⟩ := FState.land_some hc1 hnm (fun d hd => by
      rw [F.mainSet]; exact (I.mainSet d).2 ((FState.mem_frontier fst d).1 hd).1)
    have hland' : st1.land fst.nextChange = some st2 := hland
    obtain ⟨I2, s2, hs2, hr2⟩ := FState.sim_land_core I1 hr1 hrun1 hland
    rw [show (fst.headView.snapshotM W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs ms).id = fst.nextChange
      from rfl, ← hnc] at hs2
    cases hput : FObjs.putObj cobjC
        (fst.headView.snapshotM W fst.nextChange fst.frontier ⟨ag, it⟩ fst.nextId rs ms) fst.objs with
    | none => exact absurd (fdoSnapM_none_col W ag it rs fst ms hput) hf
    | some p =>
      obtain ⟨h, objs⟩ := p
      cases hputr : ObjStore.putObj objHash changeObjC
          (snapshotM cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs ms) cs.objs with
      | none => exact absurd (rdoSnapM_none_col W ag it rs cs ms hputr) hrr
      | some q =>
        obtain ⟨h', objs'⟩ := q
        have feq := fdoSnapM_none W ag it rs fst ms hput hsub hland'
        have req := rdoSnapM_none W ag it rs cs ms hputr hs1 hs2
        right
        refine ⟨_, _, _, _, _, feq, req, ⟨_, _, rfl⟩, ⟨_, _, by rw [hnc]⟩, ?_⟩
        -- the files after
        have hrep : ([Record.submit h] ++ [Record.land fst.nextChange]).foldlM FState.replay
            ({ fst with objs := objs } : FState) =
            .ok ({ ({ st2 with objs := objs } : FState) with
              log := fst.log ++ [Record.submit h] ++ [Record.land fst.nextChange] }) := by
          simp only [List.singleton_append, List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
            Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
            Option.map_some, FState.land_ol, hland']
        refine ⟨_, _, ?_, load_snapshotFolded hlr req, Built.snapshot hb hW req,
          I2.with_ol objs (fst.log ++ [Record.submit h] ++ [Record.land fst.nextChange]),
          hr2.with_ol objs (fst.log ++ [Record.submit h] ++ [Record.land fst.nextChange]), fun x => ?_⟩
        · rw [hdisk]
          exact FState.load_extend hl hput hrep
        · obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hland
          show (List.lookup x ((snapshotM cs.headView W cs.nextChange cs.frontier ⟨ag, it⟩ cs.nextId rs ms).texts ++
            cs.texts)) = st1.texts[x]?.map (·.toList)
          rw [hfr, lookup_append, ← hexp, F.texts, foldr_insert_get, htx]
          show (List.lookup x (List.map BA.entL _)).or _ = _
          rw [lookup_map_entL, or_map_toList]
  | some i =>
    by_cases hi : fst.mainSet.contains i = true
    · have him : i ∈ fst.main.toList := (I.mainSet i).1 hi
      have him' : i ∈ cs.store.repo.main := by rw [hr.main]; exact him
      have hv : (fst.changeView i = fst.headView ∧ cs.changeView i = cs.headView ∧ [i] = fst.frontier) ∨
          (∃ j ∈ fst.main.toList, fst.changeView i = fst.changeView j ∧ cs.changeView i = cs.changeView j ∧
            [i] = [j]) := .inr ⟨i, him, rfl, rfl, rfl⟩
      obtain ⟨hfresh, hnd⟩ := snap_freshM I hr rfl htx W ⟨ag, it⟩ rs _ _ _ hv ms
      have hdeps : ∀ d ∈ ((fst.changeView i).snapshotM W fst.nextChange [i] ⟨ag, it⟩ fst.nextId rs ms).deps,
          fst.changes.contains d = true := fun d hd => by
        have : d = i := List.mem_singleton.1 hd
        subst this; exact I.mainReg d him
      obtain ⟨st1, hsub⟩ := FState.submit_some
        (hcont ((fst.changeView i).snapshotM W fst.nextChange [i] ⟨ag, it⟩ fst.nextId rs ms) rfl)
      have F := submit_facts hsub
      obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core I hr hfresh hnd hdeps hsub
      have hexp := sim_snapshotM_core I hr hb rfl htx W ⟨ag, it⟩ rs _ _ _ hv ms hsub
      have hchg : st1.expandChange ((fst.changeView i).snapshotM W fst.nextChange [i] ⟨ag, it⟩ fst.nextId rs ms) =
          (snapshotM (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs ms).change := by
        rw [← hexp]; rfl
      rw [hchg] at hs1
      cases hput : FObjs.putObj cobjC
          ((fst.changeView i).snapshotM W fst.nextChange [i] ⟨ag, it⟩ fst.nextId rs ms) fst.objs with
      | none => exact absurd (fdoSnapM_some_col W ag it rs fst ms i hi hput) hf
      | some p =>
        obtain ⟨h, objs⟩ := p
        cases hputr : ObjStore.putObj objHash changeObjC
            (snapshotM (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs ms) cs.objs with
        | none => exact absurd (rdoSnapM_some_col W ag it rs cs ms i him' hputr) hrr
        | some q =>
          obtain ⟨h', objs'⟩ := q
          have feq := fdoSnapM_some W ag it rs fst ms i hi hput hsub
          have req := rdoSnapM_some W ag it rs cs ms i him' hputr hs1
          right
          refine ⟨_, _, _, _, _, feq, req, ⟨_, _, rfl⟩, ⟨_, _, by rw [hnc]⟩, ?_⟩
          have hrep : ([Record.submit h] ++ []).foldlM FState.replay ({ fst with objs := objs } : FState) =
              .ok ({ ({ st1 with objs := objs } : FState) with log := fst.log ++ [Record.submit h] }) := by
            simp only [List.append_nil, List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
              Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
              Option.map_some]
          refine ⟨_, _, ?_, load_snapshotFolded hlr req, Built.snapshot hb hW req,
            I1.with_ol objs (fst.log ++ [Record.submit h]),
            hr1.with_ol objs (fst.log ++ [Record.submit h]), fun x => ?_⟩
          · rw [hdisk]
            exact FState.load_extend hl hput hrep
          · show (List.lookup x ((snapshotM (cs.changeView i) W cs.nextChange [i] ⟨ag, it⟩ cs.nextId rs ms).texts ++
              cs.texts)) = st1.texts[x]?.map (·.toList)
            rw [lookup_append, ← hexp, F.texts, foldr_insert_get, htx]
            show (List.lookup x (List.map BA.entL _)).or _ = _
            rw [lookup_map_entL, or_map_toList]
    · have hi' : fst.mainSet.contains i = false := by simpa using hi
      have hni' : i ∉ cs.store.repo.main := by rw [hr.main, ← I.mainSet]; simpa using hi
      exact .inl ⟨_, fdoSnapM_some_not W ag it rs fst ms i hi', rdoSnapM_some_not W ag it rs cs ms i hni'⟩

/-! ## `mochi merge-heads`, computed -/

/-- The compact change `merge-heads` lands. -/
def fmhObj (st : FState) (ag it : String) : CObj := st.mergeObj ⟨ag, it⟩

open FState in
/-- **The fast merge expands to the reference merge.** -/
theorem merge_core {st st' : FState} {s : EStore} (I : st.Inv) (hr : st.SRel s) {cs : Cli.State}
    (hcs : cs.store = s) (htexts : ∀ x, cs.texts.lookup x = st.texts[x]?.map (·.toList)) (info : Meta)
    (hsub : st.submit (st.mergeObj info) = some st') :
    (st.mergeObj info).expand (st'.base st.nextChange) = cs.mergeObj info := by
  have F := submit_facts hsub
  have hdeps : ∀ d ∈ (st.mergeObj info).deps, st.changes.contains d = true :=
    fun d hd => I.mainReg d ((mem_frontier st d).1 hd).1
  have hreg : ∀ a ∈ (st'.env.anc.getD (st.mergeObj info).id {}).toList, st.changes.contains a = true :=
    fun a ha => F.anc_new_reg I hdeps (Std.TreeSet.mem_toList.1 ha)
  obtain ⟨hT, hS, hB⟩ := shown_twin I hr hcs htexts _ _ (.inl ⟨rfl, rfl⟩)
  have hfr : cs.frontier = st.frontier := I.frontier_ref (hcs ▸ hr)
  have hni : cs.nextId = st.nextId := by
    rw [BuiltBase.nextId_eq, hcs]; exact I.nextId_ref hr
  have hnc : cs.nextChange = st.nextChange := by
    unfold State.nextChange; rw [hcs]; exact I.nextChange_ref hr
  have hheads : (st.frontier.map fun i => (st.changeView i).shown) =
      (cs.frontier.map cs.changeView).map View.shown := by
    rw [hfr, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    exact (shown_twin I hr hcs htexts _ _ (.inr ⟨i, ((mem_frontier st i).1 hi).1, rfl, rfl⟩)).2.1
  have hcov : ∀ g, st'.base st.nextChange (fileKey g) = baseOf cs.headView g := by
    intro g
    rw [← hB g]
    have hb := F.base_new_lines I hdeps "f" [toString g]
    refine hb.trans ?_
    exact (sortIds_perm (base_head_perm I rfl hsub ("f" :: [toString g]))).symm
  have hcov0 : st'.base st.nextChange [] = sortIds ((sTops cs.headView).map (·.id)) := by
    rw [← hT]
    refine (F.ancTree_eq I hdeps).symm.trans ?_
    unfold ancTreeOf
    rw [← F.anc]
    rw [flatMap_congr' fun a ha => I.treeIds_idsAt (hreg a ha)]
    exact (sortIds_perm (base_head_perm I rfl hsub [])).symm
  unfold FState.mergeObj State.mergeObj
  rw [hT, hS, hheads, hni, hnc, ← hfr]
  exact mergeOf_expand cs.headView (cs.frontier.map cs.changeView) st.nextChange cs.frontier info st.nextId _ hcov hcov0

theorem fdoMH (st : FState) (ag it : String) {h : Hash} {objs : FObjs} {st1 st2 : FState}
    (hput : FObjs.putObj cobjC (fmhObj st ag it) st.objs = some (h, objs))
    (hsub : st.submit (fmhObj st ag it) = some st1) (hland : st1.land st.nextChange = some st2) :
    st.doMergeHeads ag it = .ok ({ ({ st2 with objs := objs } : FState) with log := st.log ++ [.submit h, .land st.nextChange] },
      [.append objFile (frame (cobjC.enc (fmhObj st ag it))),
       .append logFile (writeRecords Codec.bytes [.submit h, .land st.nextChange]),
       say s!"change {st.nextChange} landed\n"]) := by
  unfold FState.doMergeHeads
  simp only [bind, Except.bind, pure, Except.pure]
  rw [show st.mergeObj ⟨ag, it⟩ = fmhObj st ag it from rfl, hput]
  simp only [FState.submit_objs, hsub, Option.map_some, FState.land_objs, hland]

theorem fdoMH_col (st : FState) (ag it : String)
    (hput : FObjs.putObj cobjC (fmhObj st ag it) st.objs = none) :
    st.doMergeHeads ag it = .error "hash collision" := by
  unfold FState.doMergeHeads
  simp only [bind, Except.bind, pure, Except.pure]
  rw [show st.mergeObj ⟨ag, it⟩ = fmhObj st ag it from rfl, hput]; rfl

theorem rdoMH (cs : State) (ag it : String) {h : Hash} {objs : ObjStore Hash} {s1 s2 : EStore}
    (hput : ObjStore.putObj objHash changeObjC (BuiltMain.mhObj cs ag it) cs.objs = some (h, objs))
    (hsub : cs.store.submit (BuiltMain.mhObj cs ag it).change = some s1) (hland : s1.land cs.nextChange = some s2) :
    doMergeHeads cs ag it = .ok (⟨objs, cs.log ++ [.submit h, .land cs.nextChange], s2, (BuiltMain.mhObj cs ag it).texts ++ cs.texts⟩,
      [.append objFile (frame (changeObjC.enc (BuiltMain.mhObj cs ag it))),
       .append logFile (writeRecords Codec.bytes [.submit h, .land cs.nextChange]),
       say s!"change {cs.nextChange} landed\n"]) := by
  unfold doMergeHeads
  simp only [bind, Except.bind, pure, Except.pure]
  rw [show cs.mergeObj ⟨ag, it⟩ = BuiltMain.mhObj cs ag it from rfl, hput]
  simp only [hsub, hland]

theorem rdoMH_col (cs : State) (ag it : String)
    (hput : ObjStore.putObj objHash changeObjC (BuiltMain.mhObj cs ag it) cs.objs = none) :
    doMergeHeads cs ag it = .error "hash collision" := by
  unfold doMergeHeads
  simp only [bind, Except.bind, pure, Except.pure]
  rw [show cs.mergeObj ⟨ag, it⟩ = BuiltMain.mhObj cs ag it from rfl, hput]; rfl

/-- `mochi merge-heads` on twin repositories. -/
theorem mhStep {fd rd : Disk} {fst : FState} {cs : State}
    (hl : FState.load fd.objs fd.log = .ok fst) (hlr : Cli.load rd.objs rd.log = .ok cs) (hb : Built cs)
    (I : fst.Inv) (hr : fst.SRel cs.store) (htx : ∀ x, cs.texts.lookup x = fst.texts[x]?.map (·.toList)) (ag it : String)
    (hf : fst.doMergeHeads ag it ≠ .error "hash collision")
    (hrr : doMergeHeads cs ag it ≠ .error "hash collision") :
    ∃ fst' cs' af ar m, fst.doMergeHeads ag it = .ok (fst', af) ∧ doMergeHeads cs ag it = .ok (cs', ar) ∧
      (∃ x y, af = [.append objFile x, .append logFile y, say m]) ∧
      (∃ x y, ar = [.append objFile x, .append logFile y, say m]) ∧
      TwinInv (fd.performAll af) (rd.performAll ar) := by
  have hnc : cs.nextChange = fst.nextChange := by unfold State.nextChange; exact I.nextChange_ref hr
  have hfr : cs.frontier = fst.frontier := I.frontier_ref hr
  have hrun := built_run hb
  have hdisk : ∀ (x y : Bytes) (m : String), Disk.performAll fd [.append objFile x, .append logFile y, say m] =
      { objs := fd.objs ++ x, log := fd.log ++ y } := fun x y m => performAll_snap fd x y m
  have hcont : fst.changes.contains (fmhObj fst ag it).id = false := by
    cases hc : fst.changes.contains (fmhObj fst ag it).id with
    | false => rfl
    | true => exact absurd (I.chg_lt hc) (Nat.lt_irrefl _)
  have hdeps : ∀ d ∈ (fmhObj fst ag it).deps, fst.changes.contains d = true :=
    fun d hd => I.mainReg d ((FState.mem_frontier fst d).1 hd).1
  obtain ⟨st1, hsub⟩ := FState.submit_some hcont
  have F := submit_facts hsub
  obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core (o := fmhObj fst ag it) I hr (mergeOf_ids _ _ _ _ _ _ _).1 (mergeOf_ids _ _ _ _ _ _ _).2 hdeps hsub
  have hexp := merge_core I hr rfl htx ⟨ag, it⟩ hsub
  have hchg : st1.expandChange (fmhObj fst ag it) = (BuiltMain.mhObj cs ag it).change := by
    exact congrArg ChangeObj.change hexp
  rw [hchg] at hs1
  have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
  have hc1 := F.chg_new
  have hnm : st1.mainSet.contains fst.nextChange = false := by
    rw [F.mainSet]
    cases h : fst.mainSet.contains fst.nextChange with
    | false => rfl
    | true => exact absurd (I.chg_lt (I.mainReg _ ((I.mainSet _).1 h))) (Nat.lt_irrefl _)
  obtain ⟨st2, hland⟩ := FState.land_some hc1 hnm (fun d hd => by
    rw [F.mainSet]; exact (I.mainSet d).2 ((FState.mem_frontier fst d).1 hd).1)
  have hland' : st1.land fst.nextChange = some st2 := hland
  obtain ⟨I2, s2, hs2, hr2⟩ := FState.sim_land_core I1 hr1 hrun1 hland
  rw [show (fmhObj fst ag it).id = fst.nextChange from rfl, ← hnc] at hs2
  cases hput : FObjs.putObj cobjC (fmhObj fst ag it) fst.objs with
  | none => exact absurd (fdoMH_col fst ag it hput) hf
  | some p =>
    obtain ⟨h, objs⟩ := p
    cases hputr : ObjStore.putObj objHash changeObjC (BuiltMain.mhObj cs ag it) cs.objs with
    | none => exact absurd (rdoMH_col cs ag it hputr) hrr
    | some q =>
      obtain ⟨h', objs'⟩ := q
      have feq := fdoMH fst ag it hput hsub hland'
      have req := rdoMH cs ag it hputr hs1 hs2
      refine ⟨_, _, _, _, _, feq, req, ⟨_, _, rfl⟩, ⟨_, _, by rw [hnc]⟩, ?_⟩
      have hrep : [Record.submit h, Record.land fst.nextChange].foldlM FState.replay
          ({ fst with objs := objs } : FState) =
          .ok ({ ({ st2 with objs := objs } : FState) with
            log := fst.log ++ [Record.submit h, Record.land fst.nextChange] }) := by
        simp only [List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
          Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
          Option.map_some, FState.land_ol, hland', List.append_assoc, List.singleton_append]
      refine ⟨_, _, ?_, load_mergeHeads hlr req, .mergeHeads hb req,
        I2.with_ol objs (fst.log ++ [Record.submit h, Record.land fst.nextChange]),
        hr2.with_ol objs (fst.log ++ [Record.submit h, Record.land fst.nextChange]), fun x => ?_⟩
      · rw [hdisk]
        exact FState.load_extend hl hput hrep
      · obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hland
        show List.lookup x ((cs.mergeObj ⟨ag, it⟩).texts ++ cs.texts) = st1.texts[x]?.map (·.toList)
        rw [lookup_append, ← hexp, F.texts, foldr_insert_get, htx]
        show (List.lookup x (List.map BA.entL _)).or _ = _
        rw [lookup_map_entL, or_map_toList]
        rfl

/-! ## A mode change (C27-R-modes-land) -/

open FState in
/-- **The ancestors' tree ids are the head's.** For a change submitted on `main`'s frontier,
the base `expandEdits` uses at the tree path is the ids of the head's own tree ops.
`sim_snapshot_core` establishes exactly this inside its proof for a snapshot; a mode change
needs the same fact and nothing else about the change, so here it is on its own. -/
theorem base_tree_head {st st' : FState} {o : CObj} (I : st.Inv)
    (hoid : o.id = st.nextChange) (hodeps : o.deps = st.frontier)
    (hsub : st.submit o = some st') :
    st'.base o.id [] = sortIds (((st.head.get []).treeOps.toList).map (·.id)) := by
  have F := submit_facts hsub
  have hdeps : ∀ d ∈ o.deps, st.changes.contains d = true := by
    rw [hodeps]; intro d hd; exact I.mainReg d ((mem_frontier st d).1 hd).1
  have hanc : ∀ a, a ∈ st'.env.anc.getD o.id {} ↔ ∃ d ∈ o.deps, a = d ∨ a ∈ st.env.anc.getD d {} :=
    fun a => F.mem_anc_new a
  have hreg : ∀ a ∈ (st'.env.anc.getD o.id {}).toList, st.changes.contains a = true :=
    fun a ha => F.anc_new_reg I hdeps (Std.TreeSet.mem_toList.1 ha)
  have hmem : ∀ x, x ∈ ((st.head.get []).treeOps.toList).map (·.id) ↔
      ∃ a ∈ st'.env.anc.getD o.id {}, x ∈ st.idsAt a [] := by
    intro x
    rw [show (((st.head.get []).treeOps.toList).map (·.id)) = frcIds [] (st.head.get []) from rfl,
      I.headIds [] x]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain ⟨f, hf, hcf⟩ := I.cover c hc
      exact ⟨c, (hanc c).2 ⟨f, by rw [hodeps]; exact hf, hcf⟩, hx⟩
    · rintro ⟨a, ha, hx⟩
      obtain ⟨d, hd, had⟩ := (hanc a).1 ha
      rw [hodeps] at hd
      have hdm := ((mem_frontier st d).1 hd).1
      rcases had with rfl | had
      · exact ⟨a, hdm, hx⟩
      · exact ⟨a, I.mainAnc d hdm a had, hx⟩
  have hperm : (frcIds [] (st.head.get [])).Perm
      ((st'.env.anc.getD o.id {}).toList.flatMap (st.idsAt · [])) := by
    refine (List.perm_ext_iff_of_nodup (I.head_fok []).1.2
      (I.idsAt_flat_nodup _ (treeSet_nodup _) hreg [])).2 fun x => ?_
    rw [hmem, List.mem_flatMap]
    simp only [Std.TreeSet.mem_toList]
  rw [← F.ancTree_eq I hdeps]
  unfold ancTreeOf
  rw [← F.anc]
  rw [flatMap_congr' fun a ha => I.treeIds_idsAt (hreg a ha)]
  exact (sortIds_perm hperm).symm

/-- Main's newest change is on main. -/
theorem FState.newest_sub (st : FState) (d : ChangeId) (h : d ∈ st.newest) : d ∈ st.main.toList := by
  unfold FState.newest at h
  exact Array.mem_toList_iff.2 (Array.mem_of_back? (Option.mem_toList.1 h))

/-- The tree at main's newest change. -/
def FState.newestTree (st : FState) : FRC :=
  match st.main.back? with
  | some i => st.snapAt i []
  | none => st.head.get []

open FState in
/-- `base_tree_head` for a change submitted on main's newest change: the base `expandEdits`
uses at the tree path is the ids of that change's own tree. -/
theorem base_tree_newest {st st' : FState} {o : CObj} (I : st.Inv)
    (hoid : o.id = st.nextChange) (hodeps : o.deps = st.newest)
    (hsub : st.submit o = some st') :
    st'.base o.id [] = sortIds ((st.newestTree.treeOps.toList).map (·.id)) := by
  unfold FState.newestTree
  cases hb : st.main.back? with
  | none =>
    refine base_tree_head I hoid ?_ hsub
    have he : st.main = #[] := Array.back?_eq_none_iff.1 hb
    rw [hodeps]
    simp [FState.newest, FState.frontier, he]
  | some i =>
    have hi : i ∈ st.main.toList := Array.mem_toList_iff.2 (Array.mem_of_back? hb)
    have hd1 : o.deps = [i] := by rw [hodeps, FState.newest, hb]; rfl
    have F := submit_facts hsub
    have hdeps : ∀ d ∈ o.deps, st.changes.contains d = true := by
      rw [hd1]; intro d hd; rw [List.mem_singleton.1 hd]; exact I.mainReg i hi
    have hanc : ∀ a, a ∈ st'.env.anc.getD o.id {} ↔ ∃ d ∈ o.deps, a = d ∨ a ∈ st.env.anc.getD d {} :=
      fun a => F.mem_anc_new a
    have hreg : ∀ a ∈ (st'.env.anc.getD o.id {}).toList, st.changes.contains a = true :=
      fun a ha => F.anc_new_reg I hdeps (Std.TreeSet.mem_toList.1 ha)
    have hmem : ∀ x, x ∈ frcIds [] (st.snapAt i []) ↔
        ∃ a ∈ st'.env.anc.getD o.id {}, x ∈ st.idsAt a [] := by
      intro x
      rw [I.snapIds i hi [] x]
      constructor
      · rintro ⟨c, hc, hx⟩
        exact ⟨c, (hanc c).2 ⟨i, by rw [hd1]; exact List.mem_singleton_self i, hc⟩, hx⟩
      · rintro ⟨a, ha, hx⟩
        obtain ⟨d, hd, had⟩ := (hanc a).1 ha
        rw [hd1, List.mem_singleton] at hd
        subst hd
        exact ⟨a, had, hx⟩
    have hperm : (frcIds [] (st.snapAt i [])).Perm
        ((st'.env.anc.getD o.id {}).toList.flatMap (st.idsAt · [])) := by
      refine (List.perm_ext_iff_of_nodup (I.snap_fok i []).1.2
        (I.idsAt_flat_nodup _ (treeSet_nodup _) hreg [])).2 fun x => ?_
      refine (hmem x).trans ?_
      rw [List.mem_flatMap]
      simp only [Std.TreeSet.mem_toList]
    rw [← F.ancTree_eq I hdeps]
    unfold ancTreeOf
    rw [← F.anc]
    rw [flatMap_congr' fun a ha => I.treeIds_idsAt (hreg a ha)]
    exact (sortIds_perm hperm).symm

/-- The fast change a mode command makes: one tree edit per entry, at ids from `nextId`. -/
def fchObj (st : FState) (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (ag it : String) : CObj :=
  ⟨st.nextChange, st.newest, [], ⟨ag, it⟩,
    ops.zipIdx.map fun ((f, p, n, k), j) => .tree (st.nextId + j) (.chmod f p n k), []⟩

theorem fdoCH (st : FState) (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (ag it : String) {h : Hash} {objs : FObjs} {st1 st2 : FState}
    (hput : FObjs.putObj cobjC (fchObj st ops ag it) st.objs = some (h, objs))
    (hsub : st.submit (fchObj st ops ag it) = some st1)
    (hland : st1.land st.nextChange = some st2) :
    st.doChmods ops ag it = .ok ({ ({ st2 with objs := objs } : FState) with
        log := st.log ++ [.submit h, .land st.nextChange] },
      [.append objFile (frame (cobjC.enc (fchObj st ops ag it))),
       .append logFile (writeRecords Codec.bytes [.submit h, .land st.nextChange]),
       say s!"change {st.nextChange} landed\n"]) := by
  unfold FState.doChmods
  simp only [bind, Except.bind, pure, Except.pure]
  rw [show (⟨st.nextChange, st.newest, [], ⟨ag, it⟩,
    ops.zipIdx.map (fun x => CEdit.tree (st.nextId + x.2) (.chmod x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)),
    []⟩ : CObj) = fchObj st ops ag it from rfl, hput]
  simp only [FState.submit_objs, hsub, Option.map_some, FState.land_objs, hland]

theorem fdoCH_col (st : FState) (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (ag it : String) (hput : FObjs.putObj cobjC (fchObj st ops ag it) st.objs = none) :
    st.doChmods ops ag it = .error "hash collision" := by
  unfold FState.doChmods
  simp only [bind, Except.bind, pure, Except.pure]
  rw [show (⟨st.nextChange, st.newest, [], ⟨ag, it⟩,
    ops.zipIdx.map (fun x => CEdit.tree (st.nextId + x.2) (.chmod x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)),
    []⟩ : CObj) = fchObj st ops ag it from rfl, hput]; rfl

theorem rdoCH (cs : State) (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (ag it : String) {h : Hash} {objs : ObjStore Hash} {s1 s2 : EStore}
    (hput : ObjStore.putObj objHash changeObjC (BuiltMain.chObj cs ops ag it) cs.objs = some (h, objs))
    (hsub : cs.store.submit (BuiltMain.chObj cs ops ag it).change = some s1)
    (hland : s1.land cs.nextChange = some s2) :
    doChmods cs ops ag it = .ok (⟨objs, cs.log ++ [.submit h, .land cs.nextChange], s2, [] ++ cs.texts⟩,
      [.append objFile (frame (changeObjC.enc (BuiltMain.chObj cs ops ag it))),
       .append logFile (writeRecords Codec.bytes [.submit h, .land cs.nextChange]),
       say s!"change {cs.nextChange} landed\n"]) := by
  unfold doChmods
  simp only [bind, Except.bind, pure, Except.pure]
  rw [show (⟨⟨cs.nextChange, cs.newest, ops.zipIdx.map (fun x =>
      (⟨[], (⟨cs.nextId + x.2, .chmod x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2,
        ((List.range x.2).map (cs.nextId + ·)).reverse ++
          sortIds (((cs.newestView.get treePath).asTree.ops).map (·.id))⟩ : Tree.Op)⟩ : Edit repoRegistry)),
      [], ⟨ag, it⟩⟩, []⟩ : ChangeObj) = BuiltMain.chObj cs ops ag it from rfl, hput]
  simp only [BuiltMain.chObj] at hsub
  simp only [hsub, hland]

theorem rdoCH_col (cs : State) (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind))
    (ag it : String)
    (hput : ObjStore.putObj objHash changeObjC (BuiltMain.chObj cs ops ag it) cs.objs = none) :
    doChmods cs ops ag it = .error "hash collision" := by
  unfold doChmods
  simp only [bind, Except.bind, pure, Except.pure]
  rw [show (⟨⟨cs.nextChange, cs.newest, ops.zipIdx.map (fun x =>
      (⟨[], (⟨cs.nextId + x.2, .chmod x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2,
        ((List.range x.2).map (cs.nextId + ·)).reverse ++
          sortIds (((cs.newestView.get treePath).asTree.ops).map (·.id))⟩ : Tree.Op)⟩ : Edit repoRegistry)),
      [], ⟨ag, it⟩⟩, []⟩ : ChangeObj) = BuiltMain.chObj cs ops ag it from rfl, hput]; rfl

/-- **What the expansion makes of a mode change's edits**: each op keeps its id and raw, and
gets the view's op ids followed by the ids of this change's earlier ops -- which is exactly the
past the reference writes (C27-R-modes-land). Stated with the accumulator general, since
`expandEdits` threads one. -/
theorem expand_chmods (E : Path → List Nat) (o : CObj) (nid : Nat) :
    ∀ (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (pre : List CEdit) (j0 : Nat),
      ((pre.filter (·.key == [])).map (·.id)) = (List.range j0).map (nid + ·) →
      o.expandEdits E pre ((ops.zipIdx j0).map fun x =>
          .tree (nid + x.2) (.chmod x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2))
        = (ops.zipIdx j0).map fun x =>
            (⟨[], (⟨nid + x.2, .chmod x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2,
              ((List.range x.2).map (nid + ·)).reverse ++ E []⟩ : Tree.Op)⟩ : Edit repoRegistry)
  | [], _, _, _ => rfl
  | x :: r, pre, j0, hpre => by
    simp only [List.zipIdx_cons, List.map_cons, CObj.expandEdits, List.cons.injEq]
    constructor
    · have hk : (CEdit.tree (nid + j0)
          (Tree.Raw.chmod x.1 x.2.1 x.2.2.1 x.2.2.2)).key = ([] : Path) := rfl
      rw [hk, hpre]
    · have hnext : (((pre ++ [CEdit.tree (nid + j0)
          (.chmod x.1 x.2.1 x.2.2.1 x.2.2.2)]).filter (·.key == [])).map (·.id))
          = (List.range (j0 + 1)).map (nid + ·) := by
        rw [List.filter_append, List.map_append, hpre]
        simp [CEdit.key, CEdit.id, List.range_succ]
      exact expand_chmods E o nid r _ (j0 + 1) hnext

/-- **The twin step for a mode change** (C27-R-modes-land), `mhStep`'s shape: the fast and the
reference command make the same change and leave the twin invariant standing. The edits are
tree ops at ids from `nextId`, so `sim_submit_core`'s freshness and distinctness are
arithmetic, and the pasts the fast expansion derives are the ones the reference writes
(`expand_chmods` with `base_tree_newest`). -/
theorem chStep {fd rd : Disk} {fst : FState} {cs : State}
    (hl : FState.load fd.objs fd.log = .ok fst) (hlr : Cli.load rd.objs rd.log = .ok cs)
    (hb : Built cs) (I : fst.Inv) (hr : fst.SRel cs.store)
    (htx : ∀ x, cs.texts.lookup x = fst.texts[x]?.map (·.toList))
    (ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (ag it : String)
    (hf : fst.doChmods ops ag it ≠ .error "hash collision")
    (hrr : doChmods cs ops ag it ≠ .error "hash collision") :
    ∃ fst' cs' af ar m, fst.doChmods ops ag it = .ok (fst', af) ∧
      doChmods cs ops ag it = .ok (cs', ar) ∧
      (∃ x y, af = [.append objFile x, .append logFile y, say m]) ∧
      (∃ x y, ar = [.append objFile x, .append logFile y, say m]) ∧
      TwinInv (fd.performAll af) (rd.performAll ar) := by
  have hnc : cs.nextChange = fst.nextChange := by unfold State.nextChange; exact I.nextChange_ref hr
  have hni : cs.nextId = fst.nextId := by rw [BuiltBase.nextId_eq]; exact I.nextId_ref hr
  have hfr : cs.newest = fst.newest := by
    unfold State.newest FState.newest; rw [hr.main, Array.getLast?_toList]
  have hrun := built_run hb
  have hdisk : ∀ (x y : Bytes) (m : String), Disk.performAll fd [.append objFile x, .append logFile y, say m] =
      { objs := fd.objs ++ x, log := fd.log ++ y } := fun x y m => performAll_snap fd x y m
  have hlast : cs.store.repo.main.getLast? = fst.main.back? := by
    rw [hr.main, Array.getLast?_toList]
  have hhead : ((cs.newestView.get treePath).asTree.ops) = fst.newestTree.treeOps.toList := by
    unfold State.newestView FState.newestTree
    rw [hlast]
    cases fst.main.back? with
    | none =>
      show ((cs.store.head.get []).asTree.ops) = _
      rw [hr.head []]
      rfl
    | some i =>
      show ((cs.store.snapAt i []).asTree.ops) = _
      rw [hr.snap i []]
      rfl
  have hcont : fst.changes.contains (fchObj fst ops ag it).id = false := by
    cases hc : fst.changes.contains (fchObj fst ops ag it).id with
    | false => rfl
    | true => exact absurd (I.chg_lt hc) (Nat.lt_irrefl _)
  have hdeps : ∀ d ∈ (fchObj fst ops ag it).deps, fst.changes.contains d = true :=
    fun d hd => I.mainReg d (FState.newest_sub fst d hd)
  have hfresh : ∀ e ∈ (fchObj fst ops ag it).edits, fst.nextId ≤ e.id := by
    intro e he
    obtain ⟨x, -, hx⟩ := List.mem_map.1 he
    subst hx
    exact Nat.le_add_right _ _
  have hnd : ((fchObj fst ops ag it).edits.map CEdit.id).Nodup := by
    have he : (fchObj fst ops ag it).edits.map CEdit.id
        = (ops.zipIdx.map Prod.snd).map (fst.nextId + ·) := by
      simp only [fchObj, List.map_map, Function.comp_def, CEdit.id]
    rw [he, List.zipIdx_map_snd]
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_range' (s := 0) (n := ops.length)).imp fun h => by omega
  obtain ⟨st1, hsub⟩ := FState.submit_some hcont
  have F := submit_facts hsub
  obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core (o := fchObj fst ops ag it) I hr hfresh hnd hdeps hsub
  have hchg : st1.expandChange (fchObj fst ops ag it) = (BuiltMain.chObj cs ops ag it).change := by
    have hb0 : st1.base fst.nextChange []
        = sortIds ((fst.newestTree.treeOps.toList).map (·.id)) :=
      base_tree_newest I rfl rfl hsub
    show ((fchObj fst ops ag it).expand (st1.base (fchObj fst ops ag it).id)).change = _
    unfold CObj.expand BuiltMain.chObj
    simp only [fchObj, hnc, hfr, hni, hhead, hb0, List.zipIdx]
    rw [expand_chmods _ _ _ ops [] 0 (by simp), hb0]
  rw [hchg] at hs1
  have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
  have hc1 := F.chg_new
  have hnm : st1.mainSet.contains fst.nextChange = false := by
    rw [F.mainSet]
    cases h : fst.mainSet.contains fst.nextChange with
    | false => rfl
    | true => exact absurd (I.chg_lt (I.mainReg _ ((I.mainSet _).1 h))) (Nat.lt_irrefl _)
  obtain ⟨st2, hland⟩ := FState.land_some hc1 hnm (fun d hd => by
    rw [F.mainSet]; exact (I.mainSet d).2 (FState.newest_sub fst d hd))
  have hland' : st1.land fst.nextChange = some st2 := hland
  obtain ⟨I2, s2, hs2, hr2⟩ := FState.sim_land_core I1 hr1 hrun1 hland
  rw [show (fchObj fst ops ag it).id = fst.nextChange from rfl, ← hnc] at hs2
  cases hput : FObjs.putObj cobjC (fchObj fst ops ag it) fst.objs with
  | none => exact absurd (fdoCH_col fst ops ag it hput) hf
  | some p =>
    obtain ⟨h, objs⟩ := p
    cases hputr : ObjStore.putObj objHash changeObjC (BuiltMain.chObj cs ops ag it) cs.objs with
    | none => exact absurd (rdoCH_col cs ops ag it hputr) hrr
    | some q =>
      obtain ⟨h', objs'⟩ := q
      have feq := fdoCH fst ops ag it hput hsub hland'
      have req := rdoCH cs ops ag it hputr hs1 hs2
      refine ⟨_, _, _, _, _, feq, req, ⟨_, _, rfl⟩, ⟨_, _, by rw [hnc]⟩, ?_⟩
      have hrep : [Record.submit h, Record.land fst.nextChange].foldlM FState.replay
          ({ fst with objs := objs } : FState) =
          .ok ({ ({ st2 with objs := objs } : FState) with
            log := fst.log ++ [Record.submit h, Record.land fst.nextChange] }) := by
        simp only [List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
          Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
          Option.map_some, FState.land_ol, hland', List.append_assoc, List.singleton_append]
      refine ⟨_, _, ?_, load_chmods hlr req, .chmods hb req,
        I2.with_ol objs (fst.log ++ [Record.submit h, Record.land fst.nextChange]),
        hr2.with_ol objs (fst.log ++ [Record.submit h, Record.land fst.nextChange]), fun x => ?_⟩
      · rw [hdisk]
        exact FState.load_extend hl hput hrep
      · obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hland
        show List.lookup x ([] ++ cs.texts) = st1.texts[x]?.map (·.toList)
        rw [F.texts, List.nil_append, htx]
        rfl

/-! ## Every command -/

/-- What a command prints (as `outputs` in `Fast/CliRefine.lean`). -/
def outs (acts : List Action) : List Action := acts.filter fun a => match a with
  | .out _ | .err _ => true
  | _ => false

theorem init_disk' (d : Disk) (files : List (List String × Bytes)) :
    d.performAll (Fast.run .init d.objs d.log files) = { objs := [], log := [] } := by
  simp [Fast.run, Disk.performAll, Disk.perform, say, objFile_ne_logFile]

theorem init_disk_ref (d : Disk) (files : List (List String × Bytes)) :
    d.performAll (Cli.run .init d.objs d.log files) = { objs := [], log := [] } := by
  simp [Cli.run, Disk.performAll, Disk.perform, say, objFile_ne_logFile]

theorem fperformAll_quiet (d : Disk) (acts : List Action) (h : ∀ a ∈ acts, a.quiet = true) :
    d.performAll acts = d := performAll_quiet d acts h

theorem twinStep {fd rd : Disk} (h : TwinInv fd rd) (c : Cmd) (files : List (List String × Bytes))
    (hf : Action.err "hash collision\n" ∉ Fast.run c fd.objs fd.log files)
    (hr : Action.err "hash collision\n" ∉ Cli.run c rd.objs rd.log files) :
    outs (Fast.run c fd.objs fd.log files) = outs (Cli.run c rd.objs rd.log files) ∧
      TwinInv (fd.performAll (Fast.run c fd.objs fd.log files)) (rd.performAll (Cli.run c rd.objs rd.log files)) := by
  obtain ⟨fst, cs, hl, hlr, hb, I, hsr, htx⟩ := h
  have keep : ∀ (af ar : List Action), (∀ a ∈ af, a.quiet = true) → (∀ a ∈ ar, a.quiet = true) →
      TwinInv (fd.performAll af) (rd.performAll ar) := fun af ar h1 h2 => by
    rw [performAll_quiet fd af h1, performAll_quiet rd ar h2]
    exact ⟨fst, cs, hl, hlr, hb, I, hsr, htx⟩
  have errq : ∀ e : String, ∀ a ∈ [Action.err e], a.quiet = true := fun e a ha => by
    simp at ha; subst ha; rfl
  cases c with
  | init =>
    refine ⟨rfl, ?_⟩
    have := twinInv_init fd rd
    rw [init_disk, init_disk_ref rd []] at this
    rw [init_disk' fd files, init_disk_ref rd files]
    exact this
  | recover =>
    refine ⟨rfl, ?_⟩
    obtain ⟨ps, rs, h1, -, h3, -⟩ := FState.load_ok hl
    have ht : (readFrames fd.log).2 = [] := by
      unfold readRecords at h3
      simp only [Prod.mk.injEq] at h3
      exact List.isEmpty_iff.1 h3.2
    obtain ⟨ps', rs', h1', -, h3', -⟩ := load_ok hlr
    have ht' : (readFrames rd.log).2 = [] := by
      unfold readRecords at h3'
      simp only [Prod.mk.injEq] at h3'
      exact List.isEmpty_iff.1 h3'.2
    have hd : fd.performAll (Fast.run .recover fd.objs fd.log files) =
        { objs := frames ps, log := frames (readFrames fd.log).1 } := by
      simp [Fast.run, h1, Disk.performAll, Disk.perform, say, objFile_ne_logFile]
    have hd' : rd.performAll (Cli.run .recover rd.objs rd.log files) =
        { objs := frames ps', log := frames (readFrames rd.log).1 } := by
      simp [Cli.run, h1', Disk.performAll, Disk.perform, say, objFile_ne_logFile]
    refine ⟨fst, cs, ?_, ?_, hb, I, hsr, htx⟩
    · rw [hd, ← hl]
      apply FState.load_congr
      · rw [readFrames_frames, h1]
      · rw [readFrames_frames, ← ht]
    · rw [hd', ← hlr]
      apply load_congr
      · rw [readFrames_frames, h1']
      · rw [readFrames_frames, ← ht']
  | snapshot dir on ag it rs =>
    have ef : Fast.run (.snapshot dir on ag it rs) fd.objs fd.log files =
        if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
        match fst.doSnapshot (mkWorkspace files) on ag it rs with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Fast.run, hl]; try rfl
    have er : Cli.run (.snapshot dir on ag it rs) rd.objs rd.log files =
        if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
        match doSnapshot cs (mkWorkspace files) on ag it rs with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Cli.run, hlr]; try rfl
    rw [ef] at hf ⊢
    rw [er] at hr ⊢
    by_cases hw : wfB (mkWorkspace files) = true
    · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf hr ⊢
      have hf' : fst.doSnapshot (mkWorkspace files) on ag it rs ≠ .error "hash collision" := by
        intro he; rw [he] at hf; exact hf (List.mem_singleton.2 rfl)
      have hr' : doSnapshot cs (mkWorkspace files) on ag it rs ≠ .error "hash collision" := by
        intro he; rw [he] at hr; exact hr (List.mem_singleton.2 rfl)
      rcases snapStep hl hlr hb I hsr htx (wfB_sound hw) on ag it rs hf' hr' with
        ⟨e, he1, he2⟩ | ⟨fst', cs', af, ar, m, h1, h2, ⟨x, y, rfl⟩, ⟨x', y', rfl⟩, htw⟩
      · rw [he1, he2]
        exact ⟨by first | rfl | trivial, keep _ _ (errq _) (errq _)⟩
      · rw [h1, h2]
        exact ⟨rfl, htw⟩
    · simp only [hw, Bool.not_false, ↓reduceIte] at hf hr ⊢
      exact ⟨by first | rfl | trivial, keep _ _ (errq _) (errq _)⟩
  | mergeHeads ag it =>
    have ef : Fast.run (.mergeHeads ag it) fd.objs fd.log files =
        match fst.doMergeHeads ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Fast.run, hl]; try rfl
    have er : Cli.run (.mergeHeads ag it) rd.objs rd.log files =
        match doMergeHeads cs ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Cli.run, hlr]; try rfl
    rw [ef] at hf ⊢
    rw [er] at hr ⊢
    have hf' : fst.doMergeHeads ag it ≠ .error "hash collision" := by
      intro he; rw [he] at hf; exact hf (List.mem_singleton.2 rfl)
    have hr' : doMergeHeads cs ag it ≠ .error "hash collision" := by
      intro he; rw [he] at hr; exact hr (List.mem_singleton.2 rfl)
    obtain ⟨fst', cs', af, ar, m, h1, h2, ⟨x, y, rfl⟩, ⟨x', y', rfl⟩, htw⟩ := mhStep hl hlr hb I hsr htx ag it hf' hr'
    rw [h1, h2]
    exact ⟨rfl, htw⟩
  | chmods ag it ops =>
    have ef : Fast.run (.chmods ag it ops) fd.objs fd.log files =
        match fst.doChmods ops ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Fast.run, hl]; try rfl
    have er : Cli.run (.chmods ag it ops) rd.objs rd.log files =
        match doChmods cs ops ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Cli.run, hlr]; try rfl
    rw [ef] at hf ⊢
    rw [er] at hr ⊢
    have hf' : fst.doChmods ops ag it ≠ .error "hash collision" := by
      intro he; rw [he] at hf; exact hf (List.mem_singleton.2 rfl)
    have hr' : doChmods cs ops ag it ≠ .error "hash collision" := by
      intro he; rw [he] at hr; exact hr (List.mem_singleton.2 rfl)
    obtain ⟨fst', cs', af, ar, m, h1, h2, ⟨x, y, rfl⟩, ⟨x', y', rfl⟩, htw⟩ :=
      chStep hl hlr hb I hsr htx ops ag it hf' hr'
    rw [h1, h2]
    exact ⟨rfl, htw⟩
  | log =>
    have ef : Fast.run .log fd.objs fd.log files = fst.showLog := by simp only [Fast.run, hl]
    have er : Cli.run .log rd.objs rd.log files = showLog cs := by simp only [Cli.run, hlr]
    rw [ef, er, I.showLog_eq hsr]
    exact ⟨rfl, keep _ _ (by rw [← I.showLog_eq hsr]; exact fshowLog_quiet fst) (showLog_quiet cs)⟩
  | «show» at_ p =>
    cases at_ with
    | none =>
      have ef : Fast.run (.show none p) fd.objs fd.log files = FState.showView fst.headView p := by
        simp only [Fast.run, hl]
      have er : Cli.run (.show none p) rd.objs rd.log files = showView cs.headView p := by
        simp only [Cli.run, hlr]
      rw [ef, er, I.showHead_eq hsr htx p]
      exact ⟨by first | rfl | trivial, keep _ _ (showView_quiet _ _) (showView_quiet _ _)⟩
    | some i =>
      have ef : Fast.run (.show (some i) p) fd.objs fd.log files =
          if fst.mainSet.contains i then FState.showView (fst.changeView i) p
          else [.err s!"change {i} has not landed\n"] := by
        simp only [Fast.run, hl]
      have er : Cli.run (.show (some i) p) rd.objs rd.log files =
          if i ∈ cs.store.repo.main then showView (cs.changeView i) p
          else [.err s!"change {i} has not landed\n"] := by
        simp only [Cli.run, hlr]
      rw [ef, er]
      by_cases hi : fst.mainSet.contains i = true
      · have hi' : i ∈ cs.store.repo.main := by rw [hsr.main]; exact (I.mainSet i).1 hi
        simp only [hi, hi', ↓reduceIte]
        rw [I.showChange_eq hsr htx i p]
        exact ⟨by first | rfl | trivial, keep _ _ (showView_quiet _ _) (showView_quiet _ _)⟩
      · have hi' : i ∉ cs.store.repo.main := by rw [hsr.main, ← I.mainSet]; exact hi
        simp only [hi, hi', ↓reduceIte, Bool.false_eq_true]
        exact ⟨by first | rfl | trivial, keep _ _ (errq _) (errq _)⟩
  | merge c =>
    have ef : Fast.run (.merge c) fd.objs fd.log files = match fst.land c with
        | some _ => [.append logFile (writeRecords Codec.bytes [.land c]), say s!"change {c} landed\n"]
        | none => [.err s!"cannot land change {c}\n"] := by
      simp only [Fast.run, hl]; try rfl
    have er : Cli.run (.merge c) rd.objs rd.log files = match cs.store.land c with
        | some _ => [.append logFile (writeRecords Codec.bytes [.land c]), say s!"change {c} landed\n"]
        | none => [.err s!"cannot land change {c}\n"] := by
      simp only [Cli.run, hlr]; try rfl
    rw [ef, er]
    cases hland : fst.land c with
    | none =>
      rw [FState.sim_land_none_core I hsr hland]
      exact ⟨by first | rfl | trivial, keep _ _ (errq _) (errq _)⟩
    | some st' =>
      obtain ⟨I', s', hs', hr'⟩ := FState.sim_land_core I hsr (built_run hb) hland
      rw [hs']
      refine ⟨rfl, ?_⟩
      rw [performAll_log, performAll_log]
      refine ⟨_, _, FState.load_extend_log hl (st' := { st' with log := fst.log ++ [.land c] }) ?_,
        load_extend_log hlr (st' := { cs with store := s', log := cs.log ++ [.land c] })
          (by simp [Cli.replay, hs', bind, Except.bind, pure, Except.pure]), .merge hb hs', I'.with_ol st'.objs (fst.log ++ [.land c]),
        hr'.with_ol st'.objs (fst.log ++ [.land c]), fun x => ?_⟩
      · simp [FState.replay, hland, bind, Except.bind, pure, Except.pure]
      · obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hland
        exact htx x

end Mochi.Impl.Fast
