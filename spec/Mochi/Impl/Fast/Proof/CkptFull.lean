import Mochi.Impl.Fast.Proof.CkptInv

/-!
# Files written by the fast `mochi`, loaded in full

`FGood O L B`: the objects `O` and log `L` load to `B`, which satisfies the
store invariant (`Inv`, with a reference store it simulates), `Shape`,
`SubOK`, `TKeys`; the frames of `O` are distinct and each is a submitted
change. Kept by `mochi snapshot` and `mochi merge`.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

structure FGood (O L : Bytes) (B : FState) : Prop where
  load : FState.load O L = .ok B
  inv : B.Inv
  ghost : ∃ s, EStore.Run EStore.init s ∧ B.SRel s
  shape : B.Shape
  sub : B.SubOK
  tkeys : B.TKeys
  nodup : (readFrames O).1.Nodup
  dec : ∀ f ∈ (readFrames O).1, QC (fun c => B.changes.contains c) f

theorem fgood_init : FGood [] [] default := by
  refine ⟨?_, FState.inv_empty, ⟨_, .refl _, srel_init⟩, ⟨fun p => ?_, fun i p => ?_⟩,
    ⟨default, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c => ?_⟩, fun c hc => ?_, ?_, ?_⟩
  · exact FState.load_of (ps := []) (rs := []) readFrames_nil rfl
      (by have := readRecords_write Codec.bytes ([] : List (Record Hash)); exact this) rfl
  · show FState.ShapeOK p ((∅ : PMapF).get p)
    rw [FState.empty_get]; exact FState.shapeOK_empty p
  · show FState.ShapeOK p (((∅ : Std.HashMap ChangeId PMapF).getD i {}).get p)
    rw [Std.HashMap.getD_empty, FState.empty_get]; exact FState.shapeOK_empty p
  · show (∅ : Std.HashMap ChangeId CObj)[c]? = ((∅ : Std.HashMap ChangeId CObj)[c]?).map CObj.strip
    simp
  · exact absurd hc (by simp [show (default : FState).treeOps = ∅ from rfl])
  · rw [readFrames_nil]; exact List.nodup_nil
  · rw [readFrames_nil]; intro f hf; cases hf

/-- Every entry of a store built by putting frames is one of them (or was there). -/
theorem putF_mem : ∀ (ps : List Bytes) (s s' : ObjStore Cli.Hash), ps.foldlM putF s = some s' →
    ∀ p ∈ s'.objs, p ∈ s.objs ∨ p.2 ∈ ps
  | [], s, s', h, p, hp => by cases h; exact .inl hp
  | b :: ps, s, s', h, p, hp => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    cases h1 : putF s b with
    | none => rw [h1] at h; cases h
    | some s1 =>
      rw [h1] at h
      rcases putF_mem ps s1 s' h p hp with h2 | h2
      · unfold putF ObjStore.put at h1
        split at h1
        · split at h1
          · cases h1; exact .inl h2
          · cases h1
        · cases h1
          rcases List.mem_cons.1 h2 with rfl | h3
          · exact .inr (.head _)
          · exact .inl h3
      · exact .inr (.tail _ h2)

theorem FGood.store {O L : Bytes} {B : FState} (G : FGood O L B) :
    ∀ p ∈ B.objs.view.objs, QC (fun c => B.changes.contains c) p.2 := by
  obtain ⟨ps, rs, h1, h2, -, -⟩ := FState.load_ok G.load
  have h2' : ps.foldlM putF ObjStore.empty = some B.objs.view := by
    rw [show (ObjStore.empty : ObjStore Cli.Hash) = ({} : FObjs).view from rfl,
      FState.foldlM_putF_view, h2]; rfl
  intro p hp
  rcases putF_mem ps _ _ h2' p hp with h | h
  · cases h
  · exact G.dec _ (by rw [h1]; exact h)

/-! ## Snapshot -/

section
variable (W : Workspace) (ag it : String)

theorem doSnap_none_ok {B B2 : FState} {acts : List Action} (h : B.doSnapshot W none ag it rd = .ok (B2, acts)) :
    ∃ hh objs st1 st2,
      FObjs.putObj cobjC (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd) B.objs = some (hh, objs) ∧
      B.submit (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd) = some st1 ∧
      st1.land B.nextChange = some st2 := by
  cases hp : FObjs.putObj cobjC (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd) B.objs with
  | none => rw [fdoSnap_none_col W ag it rd B hp] at h; cases h
  | some q =>
    obtain ⟨hh, objs⟩ := q
    cases hs : B.submit (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd) with
    | none => rw [FState.doSnap_sub_none W ag it B hp hs] at h; cases h
    | some st1 =>
      cases hl : st1.land B.nextChange with
      | none => rw [FState.doSnap_land_none W ag it B hp hs hl] at h; cases h
      | some st2 => exact ⟨hh, objs, st1, st2, rfl, rfl, hl⟩

theorem doSnapM_none_ok {B B2 : FState} {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {acts : List Action} (h : B.doSnapshotFolded W none ag it rd ms = .ok (B2, acts)) :
    ∃ hh objs st1 st2,
      FObjs.putObj cobjC (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms) B.objs = some (hh, objs) ∧
      B.submit (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms) = some st1 ∧
      st1.land B.nextChange = some st2 := by
  cases hp : FObjs.putObj cobjC (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms) B.objs with
  | none => rw [fdoSnapM_none_col W ag it rd B ms hp] at h; cases h
  | some q =>
    obtain ⟨hh, objs⟩ := q
    cases hs : B.submit (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms) with
    | none => rw [FState.doSnapM_sub_none W ag it B ms hp hs] at h; cases h
    | some st1 =>
      cases hl : st1.land B.nextChange with
      | none => rw [FState.doSnapM_land_none W ag it B ms hp hs hl] at h; cases h
      | some st2 => exact ⟨hh, objs, st1, st2, rfl, rfl, hl⟩

theorem doSnap_sub_none' (st : FState) (i : ChangeId) (hi : st.mainSet.contains i = true) {h : Cli.Hash}
    {objs : FObjs}
    (hput : FObjs.putObj cobjC ((st.changeView i).snapshot W st.nextChange [i] ⟨ag, it⟩ st.nextId rd) st.objs = some (h, objs))
    (hsub : st.submit ((st.changeView i).snapshot W st.nextChange [i] ⟨ag, it⟩ st.nextId rd) = none) :
    st.doSnapshot W (some i) ag it rd = .error "duplicate change id" := by
  unfold FState.doSnapshot
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_none]
  rfl

theorem doSnapM_sub_none' (st : FState) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (i : ChangeId) (hi : st.mainSet.contains i = true) {h : Cli.Hash}
    {objs : FObjs}
    (hput : FObjs.putObj cobjC ((st.changeView i).snapshotM W st.nextChange [i] ⟨ag, it⟩ st.nextId rd ms) st.objs = some (h, objs))
    (hsub : st.submit ((st.changeView i).snapshotM W st.nextChange [i] ⟨ag, it⟩ st.nextId rd ms) = none) :
    st.doSnapshotFolded W (some i) ag it rd ms = .error "duplicate change id" := by
  unfold FState.doSnapshotFolded
  simp only [bind, Except.bind, pure, Except.pure, hi, ↓reduceIte, Option.isNone_some, Bool.false_eq_true]
  rw [hput]
  simp only [FState.submit_objs, hsub, Option.map_none]
  rfl

theorem doSnap_some_ok {B B2 : FState} {acts : List Action} {i : ChangeId}
    (h : B.doSnapshot W (some i) ag it rd = .ok (B2, acts)) :
    B.mainSet.contains i = true ∧ ∃ hh objs st1,
      FObjs.putObj cobjC ((B.changeView i).snapshot W B.nextChange [i] ⟨ag, it⟩ B.nextId rd) B.objs = some (hh, objs) ∧
      B.submit ((B.changeView i).snapshot W B.nextChange [i] ⟨ag, it⟩ B.nextId rd) = some st1 := by
  cases hi : B.mainSet.contains i with
  | false => rw [fdoSnap_some_not W ag it rd B i hi] at h; cases h
  | true =>
    refine ⟨rfl, ?_⟩
    cases hp : FObjs.putObj cobjC ((B.changeView i).snapshot W B.nextChange [i] ⟨ag, it⟩ B.nextId rd) B.objs with
    | none => rw [fdoSnap_some_col W ag it rd B i hi hp] at h; cases h
    | some q =>
      obtain ⟨hh, objs⟩ := q
      cases hs : B.submit ((B.changeView i).snapshot W B.nextChange [i] ⟨ag, it⟩ B.nextId rd) with
      | none => rw [doSnap_sub_none' W ag it B i hi hp hs] at h; cases h
      | some st1 => exact ⟨hh, objs, st1, rfl, rfl⟩

theorem doSnapM_some_ok {B B2 : FState} {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {acts : List Action} {i : ChangeId}
    (h : B.doSnapshotFolded W (some i) ag it rd ms = .ok (B2, acts)) :
    B.mainSet.contains i = true ∧ ∃ hh objs st1,
      FObjs.putObj cobjC ((B.changeView i).snapshotM W B.nextChange [i] ⟨ag, it⟩ B.nextId rd ms) B.objs = some (hh, objs) ∧
      B.submit ((B.changeView i).snapshotM W B.nextChange [i] ⟨ag, it⟩ B.nextId rd ms) = some st1 := by
  cases hi : B.mainSet.contains i with
  | false => rw [fdoSnapM_some_not W ag it rd B ms i hi] at h; cases h
  | true =>
    refine ⟨rfl, ?_⟩
    cases hp : FObjs.putObj cobjC ((B.changeView i).snapshotM W B.nextChange [i] ⟨ag, it⟩ B.nextId rd ms) B.objs with
    | none => rw [fdoSnapM_some_col W ag it rd B ms i hi hp] at h; cases h
    | some q =>
      obtain ⟨hh, objs⟩ := q
      cases hs : B.submit ((B.changeView i).snapshotM W B.nextChange [i] ⟨ag, it⟩ B.nextId rd ms) with
      | none => rw [doSnapM_sub_none' W ag it B ms i hi hp hs] at h; cases h
      | some st1 => exact ⟨hh, objs, st1, rfl, rfl⟩

end

/-- The frames after appending a fresh object. -/
theorem fgood_frames {O : Bytes} {B : FState} (hO : (readFrames O).2 = []) (I : B.Inv)
    (hn : (readFrames O).1.Nodup) (hd : ∀ f ∈ (readFrames O).1, QC (fun c => B.changes.contains c) f)
    (o : CObj) (ho : o.id = B.nextChange) (C : ChangeId → Bool) (hC : ∀ c, B.changes.contains c = true → C c = true)
    (hCo : C o.id = true) :
    (readFrames (O ++ frame (cobjC.enc o))).1.Nodup ∧
      ∀ f ∈ (readFrames (O ++ frame (cobjC.enc o))).1, QC C f := by
  rw [readFrames_append_clean _ _ hO, readFrames_frame]
  have hnot : cobjC.enc o ∉ (readFrames O).1 := by
    intro hm
    obtain ⟨o', h1, h2⟩ := hd _ hm
    rw [cobjC.decode_encode] at h1; cases h1
    exact absurd (I.chg_lt h2) (by rw [ho]; exact Nat.lt_irrefl _)
  refine ⟨List.nodup_append.2 ⟨hn, by simp, fun a ha b hb hab => ?_⟩, fun f hf => ?_⟩
  · rw [List.mem_singleton] at hb; subst hab; subst hb; exact hnot ha
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨o', h1, h2⟩ := hd f hf
      exact ⟨o', h1, hC _ h2⟩
    · rw [List.mem_singleton] at hf; subst hf
      exact ⟨o, cobjC.decode_encode o, hCo⟩

theorem fgood_clean {O L : Bytes} {B : FState} (G : FGood O L B) : (readFrames O).2 = [] := by
  obtain ⟨ps, rs, h1, -, -, -⟩ := FState.load_ok G.load
  rw [h1]

/-- `mochi snapshot` keeps `FGood`. -/
theorem fgood_snap {O L : Bytes} {B B2 : FState} (G : FGood O L B) {W : Workspace} {on : Option ChangeId}
    {ag it : String} {acts : List Action} (h : B.doSnapshot W on ag it rd = .ok (B2, acts)) :
    ∃ p recs m, acts = [.append objFile (frame p), .append logFile (writeRecords Codec.bytes recs), say m] ∧
      recs ≠ [] ∧ FGood (O ++ frame p) (L ++ writeRecords Codec.bytes recs) B2 := by
  obtain ⟨s, hrun, hr⟩ := G.ghost
  have I := G.inv
  let cs : Cli.State := ⟨ObjStore.empty, [], s, B.texts.toList.map BA.entL⟩
  have htx : ∀ x, cs.texts.lookup x = B.texts[x]?.map (·.toList) := fun x => toList_lookupL B.texts x
  have hcont : ∀ (o : CObj), o.id = B.nextChange → B.changes.contains o.id = false := by
    intro o ho
    cases hc : B.changes.contains o.id with
    | false => rfl
    | true => exact absurd (I.chg_lt hc) (by rw [ho]; exact Nat.lt_irrefl _)
  cases on with
  | none =>
    obtain ⟨hh, objs, st1, st2, hput, hsub, hland⟩ := doSnap_none_ok W ag it h
    rw [fdoSnap_none W ag it rd B hput hsub hland] at h
    cases h
    have hv : (B.headView = B.headView ∧ cs.headView = cs.headView ∧ B.frontier = B.frontier) ∨
        (∃ i ∈ B.main.toList, B.headView = B.changeView i ∧ cs.headView = cs.changeView i ∧
          B.frontier = [i]) := .inl ⟨rfl, rfl, rfl⟩
    obtain ⟨hfresh, hnd⟩ := snap_fresh I hr rfl htx W ⟨ag, it⟩ rd _ _ _ hv
    have hdeps : ∀ d ∈ (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd).deps,
        B.changes.contains d = true := fun d hd => I.mainReg d ((FState.mem_frontier B d).1 hd).1
    have F := submit_facts hsub
    obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core I hr hfresh hnd hdeps hsub
    have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
    obtain ⟨I2, s2, hs2, hr2⟩ := FState.sim_land_core I1 hr1 hrun1 hland
    have hrun2 : EStore.Run EStore.init s2 := run_snoc hrun1 (EStore.Step.land _ hs2)
    have hrep : ([Record.submit hh] ++ [Record.land B.nextChange]).foldlM FState.replay
        ({ B with objs := objs } : FState) =
        .ok ({ ({ st2 with objs := objs } : FState) with
          log := B.log ++ ([Record.submit hh] ++ [Record.land B.nextChange]) }) := by
      simp only [List.singleton_append, List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
        Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
        Option.map_some, FState.land_ol, hland, List.append_assoc]
    have hc2 : ∀ c, st2.changes.contains c = st1.changes.contains c := by
      obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hland; intro c; rfl
    have hfr := fgood_frames (fgood_clean G) I G.nodup G.dec
      (B.headView.snapshot W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd) rfl
      (fun c => st2.changes.contains c)
      (fun c hc => by rw [hc2, F.changes, Std.HashMap.contains_insert, hc, Bool.or_true])
      (by rw [hc2, F.changes, Std.HashMap.contains_insert]; simp)
    refine ⟨_, _, _, rfl, by simp, FState.load_extend G.load hput hrep, I2.with_ol _ _,
      ⟨s2, hrun2, hr2.with_ol _ _⟩, ((G.shape.submit hsub).land hland).with_ol _ _,
      ((G.sub.submit I hsub).land hland).with_ol _ _, ((G.tkeys.submit hsub).land hland).with_ol _ _,
      hfr.1, hfr.2⟩
  | some i =>
    obtain ⟨hi, hh, objs, st1, hput, hsub⟩ := doSnap_some_ok W ag it h
    rw [fdoSnap_some W ag it rd B i hi hput hsub] at h
    cases h
    have him : i ∈ B.main.toList := (I.mainSet i).1 hi
    have hv : (B.changeView i = B.headView ∧ cs.changeView i = cs.headView ∧ [i] = B.frontier) ∨
        (∃ j ∈ B.main.toList, B.changeView i = B.changeView j ∧ cs.changeView i = cs.changeView j ∧
          [i] = [j]) := .inr ⟨i, him, rfl, rfl, rfl⟩
    obtain ⟨hfresh, hnd⟩ := snap_fresh I hr rfl htx W ⟨ag, it⟩ rd _ _ _ hv
    have hdeps : ∀ d ∈ ((B.changeView i).snapshot W B.nextChange [i] ⟨ag, it⟩ B.nextId rd).deps,
        B.changes.contains d = true := fun d hd => by
      have : d = i := List.mem_singleton.1 hd
      subst this; exact I.mainReg d him
    have F := submit_facts hsub
    obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core I hr hfresh hnd hdeps hsub
    have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
    have hrep : ([Record.submit hh] ++ []).foldlM FState.replay ({ B with objs := objs } : FState) =
        .ok ({ ({ st1 with objs := objs } : FState) with log := B.log ++ ([Record.submit hh] ++ []) }) := by
      simp only [List.append_nil, List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
        Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
        Option.map_some]
    have hfr := fgood_frames (fgood_clean G) I G.nodup G.dec
      ((B.changeView i).snapshot W B.nextChange [i] ⟨ag, it⟩ B.nextId rd) rfl
      (fun c => st1.changes.contains c)
      (fun c hc => by rw [F.changes, Std.HashMap.contains_insert, hc, Bool.or_true])
      (by rw [F.changes, Std.HashMap.contains_insert]; simp)
    refine ⟨_, _, _, rfl, by simp, FState.load_extend G.load hput hrep, I1.with_ol _ _,
      ⟨s1, hrun1, hr1.with_ol _ _⟩, (G.shape.submit hsub).with_ol _ _,
      (G.sub.submit I hsub).with_ol _ _, (G.tkeys.submit hsub).with_ol _ _, hfr.1, hfr.2⟩

theorem fgood_snapM {O L : Bytes} {B B2 : FState} (G : FGood O L B) {W : Workspace} {on : Option ChangeId}
    {ag it : String} {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {acts : List Action} (h : B.doSnapshotFolded W on ag it rd ms = .ok (B2, acts)) :
    ∃ p recs m, acts = [.append objFile (frame p), .append logFile (writeRecords Codec.bytes recs), say m] ∧
      recs ≠ [] ∧ FGood (O ++ frame p) (L ++ writeRecords Codec.bytes recs) B2 := by
  obtain ⟨s, hrun, hr⟩ := G.ghost
  have I := G.inv
  let cs : Cli.State := ⟨ObjStore.empty, [], s, B.texts.toList.map BA.entL⟩
  have htx : ∀ x, cs.texts.lookup x = B.texts[x]?.map (·.toList) := fun x => toList_lookupL B.texts x
  have hcont : ∀ (o : CObj), o.id = B.nextChange → B.changes.contains o.id = false := by
    intro o ho
    cases hc : B.changes.contains o.id with
    | false => rfl
    | true => exact absurd (I.chg_lt hc) (by rw [ho]; exact Nat.lt_irrefl _)
  cases on with
  | none =>
    obtain ⟨hh, objs, st1, st2, hput, hsub, hland⟩ := doSnapM_none_ok W ag it h
    rw [fdoSnapM_none W ag it rd B ms hput hsub hland] at h
    cases h
    have hv : (B.headView = B.headView ∧ cs.headView = cs.headView ∧ B.frontier = B.frontier) ∨
        (∃ i ∈ B.main.toList, B.headView = B.changeView i ∧ cs.headView = cs.changeView i ∧
          B.frontier = [i]) := .inl ⟨rfl, rfl, rfl⟩
    obtain ⟨hfresh, hnd⟩ := snap_freshM I hr rfl htx W ⟨ag, it⟩ rd _ _ _ hv ms
    have hdeps : ∀ d ∈ (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms).deps,
        B.changes.contains d = true := fun d hd => I.mainReg d ((FState.mem_frontier B d).1 hd).1
    have F := submit_facts hsub
    obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core I hr hfresh hnd hdeps hsub
    have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
    obtain ⟨I2, s2, hs2, hr2⟩ := FState.sim_land_core I1 hr1 hrun1 hland
    have hrun2 : EStore.Run EStore.init s2 := run_snoc hrun1 (EStore.Step.land _ hs2)
    have hrep : ([Record.submit hh] ++ [Record.land B.nextChange]).foldlM FState.replay
        ({ B with objs := objs } : FState) =
        .ok ({ ({ st2 with objs := objs } : FState) with
          log := B.log ++ ([Record.submit hh] ++ [Record.land B.nextChange]) }) := by
      simp only [List.singleton_append, List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
        Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
        Option.map_some, FState.land_ol, hland, List.append_assoc]
    have hc2 : ∀ c, st2.changes.contains c = st1.changes.contains c := by
      obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hland; intro c; rfl
    have hfr := fgood_frames (fgood_clean G) I G.nodup G.dec
      (B.headView.snapshotM W B.nextChange B.frontier ⟨ag, it⟩ B.nextId rd ms) rfl
      (fun c => st2.changes.contains c)
      (fun c hc => by rw [hc2, F.changes, Std.HashMap.contains_insert, hc, Bool.or_true])
      (by rw [hc2, F.changes, Std.HashMap.contains_insert]; simp)
    refine ⟨_, _, _, rfl, by simp, FState.load_extend G.load hput hrep, I2.with_ol _ _,
      ⟨s2, hrun2, hr2.with_ol _ _⟩, ((G.shape.submit hsub).land hland).with_ol _ _,
      ((G.sub.submit I hsub).land hland).with_ol _ _, ((G.tkeys.submit hsub).land hland).with_ol _ _,
      hfr.1, hfr.2⟩
  | some i =>
    obtain ⟨hi, hh, objs, st1, hput, hsub⟩ := doSnapM_some_ok W ag it h
    rw [fdoSnapM_some W ag it rd B ms i hi hput hsub] at h
    cases h
    have him : i ∈ B.main.toList := (I.mainSet i).1 hi
    have hv : (B.changeView i = B.headView ∧ cs.changeView i = cs.headView ∧ [i] = B.frontier) ∨
        (∃ j ∈ B.main.toList, B.changeView i = B.changeView j ∧ cs.changeView i = cs.changeView j ∧
          [i] = [j]) := .inr ⟨i, him, rfl, rfl, rfl⟩
    obtain ⟨hfresh, hnd⟩ := snap_freshM I hr rfl htx W ⟨ag, it⟩ rd _ _ _ hv ms
    have hdeps : ∀ d ∈ ((B.changeView i).snapshotM W B.nextChange [i] ⟨ag, it⟩ B.nextId rd ms).deps,
        B.changes.contains d = true := fun d hd => by
      have : d = i := List.mem_singleton.1 hd
      subst this; exact I.mainReg d him
    have F := submit_facts hsub
    obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core I hr hfresh hnd hdeps hsub
    have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
    have hrep : ([Record.submit hh] ++ []).foldlM FState.replay ({ B with objs := objs } : FState) =
        .ok ({ ({ st1 with objs := objs } : FState) with log := B.log ++ ([Record.submit hh] ++ []) }) := by
      simp only [List.append_nil, List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
        Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
        Option.map_some]
    have hfr := fgood_frames (fgood_clean G) I G.nodup G.dec
      ((B.changeView i).snapshotM W B.nextChange [i] ⟨ag, it⟩ B.nextId rd ms) rfl
      (fun c => st1.changes.contains c)
      (fun c hc => by rw [F.changes, Std.HashMap.contains_insert, hc, Bool.or_true])
      (by rw [F.changes, Std.HashMap.contains_insert]; simp)
    refine ⟨_, _, _, rfl, by simp, FState.load_extend G.load hput hrep, I1.with_ol _ _,
      ⟨s1, hrun1, hr1.with_ol _ _⟩, (G.shape.submit hsub).with_ol _ _,
      (G.sub.submit I hsub).with_ol _ _, (G.tkeys.submit hsub).with_ol _ _, hfr.1, hfr.2⟩

/-- `mochi merge` keeps `FGood`. -/
theorem fgood_merge {O L : Bytes} {B B2 : FState} (G : FGood O L B) {c : ChangeId} (h : B.land c = some B2) :
    FGood O (L ++ writeRecords Codec.bytes [.land c]) { B2 with log := B.log ++ [.land c] } := by
  obtain ⟨s, hrun, hr⟩ := G.ghost
  obtain ⟨I', s', hs', hr'⟩ := FState.sim_land_core G.inv hr hrun h
  have hc2 : ∀ c, B2.changes.contains c = B.changes.contains c := by
    obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts h; intro c; rfl
  have ho : B2.objs = B.objs := FState.land_objs_eq h
  refine ⟨FState.load_extend_log G.load (by simp [FState.replay, h, bind, Except.bind, pure, Except.pure]),
    by have := I'.with_ol B2.objs (B.log ++ [.land c]); exact this,
    ⟨s', run_snoc hrun (EStore.Step.land _ hs'), by have := hr'.with_ol B2.objs (B.log ++ [.land c]); exact this⟩,
    by have := (G.shape.land h).with_ol B2.objs (B.log ++ [.land c]); exact this,
    by have := (G.sub.land h).with_ol B2.objs (B.log ++ [.land c]); exact this,
    by have := (G.tkeys.land h).with_ol B2.objs (B.log ++ [.land c]); exact this,
    G.nodup, fun f hf => ?_⟩
  obtain ⟨o, h1, h2⟩ := G.dec f hf
  exact ⟨o, h1, by show B2.changes.contains o.id = true; rw [hc2]; exact h2⟩


theorem doMH_ok {B B2 : FState} {ag it : String} {acts : List Action} (h : B.doMergeHeads ag it = .ok (B2, acts)) :
    ∃ hh objs st1 st2, FObjs.putObj cobjC (fmhObj B ag it) B.objs = some (hh, objs) ∧
      B.submit (fmhObj B ag it) = some st1 ∧ st1.land B.nextChange = some st2 := by
  cases hp : FObjs.putObj cobjC (fmhObj B ag it) B.objs with
  | none => rw [fdoMH_col B ag it hp] at h; cases h
  | some q =>
    obtain ⟨hh, objs⟩ := q
    unfold FState.doMergeHeads at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    rw [show (⟨B.nextChange, B.frontier, [], ⟨ag, it⟩, [], []⟩ : CObj) = fmhObj B ag it from rfl, hp] at h
    simp only [FState.submit_objs] at h
    cases hs : B.submit (fmhObj B ag it) with
    | none => rw [hs] at h; cases h
    | some st1 =>
      rw [hs] at h
      simp only [Option.map_some, FState.land_objs] at h
      cases hl : st1.land B.nextChange with
      | none => rw [hl] at h; cases h
      | some st2 => exact ⟨hh, objs, st1, st2, rfl, rfl, hl⟩

/-- `mochi merge-heads` keeps `FGood`. -/
theorem doCH_ok {B B2 : FState} {ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)}
    {ag it : String} {acts : List Action} (h : B.doChmods ops ag it = .ok (B2, acts)) :
    ∃ hh objs st1 st2, FObjs.putObj cobjC (fchObj B ops ag it) B.objs = some (hh, objs) ∧
      B.submit (fchObj B ops ag it) = some st1 ∧ st1.land B.nextChange = some st2 := by
  cases hp : FObjs.putObj cobjC (fchObj B ops ag it) B.objs with
  | none => rw [fdoCH_col B ops ag it hp] at h; cases h
  | some q =>
    obtain ⟨hh, objs⟩ := q
    unfold FState.doChmods at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    rw [show (⟨B.nextChange, B.newest, [], ⟨ag, it⟩,
      ops.zipIdx.map (fun x => CEdit.tree (B.nextId + x.2)
        (.chmod x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)), []⟩ : CObj) = fchObj B ops ag it from rfl, hp] at h
    simp only [FState.submit_objs] at h
    cases hs : B.submit (fchObj B ops ag it) with
    | none => rw [hs] at h; cases h
    | some st1 =>
      rw [hs] at h
      simp only [Option.map_some, FState.land_objs] at h
      cases hl : st1.land B.nextChange with
      | none => rw [hl] at h; cases h
      | some st2 => exact ⟨hh, objs, st1, st2, rfl, rfl, hl⟩

/-- **A mode change keeps the checkpoint's goodness** (C27-R-modes-land), `fgood_mergeHeads`'
proof with the tree edits' freshness and distinctness given to `sim_submit_core`. -/
theorem fgood_chmods {O L : Bytes} {B B2 : FState} (G : FGood O L B)
    {ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {ag it : String}
    {acts : List Action} (h : B.doChmods ops ag it = .ok (B2, acts)) :
    ∃ p recs m, acts = [.append objFile (frame p), .append logFile (writeRecords Codec.bytes recs), say m] ∧
      recs ≠ [] ∧ FGood (O ++ frame p) (L ++ writeRecords Codec.bytes recs) B2 := by
  obtain ⟨s, hrun, hr⟩ := G.ghost
  have I := G.inv
  obtain ⟨hh, objs, st1, st2, hput, hsub, hland⟩ := doCH_ok h
  rw [fdoCH B ops ag it hput hsub hland] at h
  cases h
  have hcont : B.changes.contains (fchObj B ops ag it).id = false := by
    cases hc : B.changes.contains (fchObj B ops ag it).id with
    | false => rfl
    | true => exact absurd (I.chg_lt hc) (Nat.lt_irrefl _)
  have hdeps : ∀ d ∈ (fchObj B ops ag it).deps, B.changes.contains d = true :=
    fun d hd => I.mainReg d (FState.newest_sub B d hd)
  have hfresh : ∀ e ∈ (fchObj B ops ag it).edits, B.nextId ≤ e.id := by
    intro e he
    obtain ⟨x, -, hx⟩ := List.mem_map.1 he
    subst hx
    exact Nat.le_add_right _ _
  have hnd : ((fchObj B ops ag it).edits.map CEdit.id).Nodup := by
    have he : (fchObj B ops ag it).edits.map CEdit.id
        = (ops.zipIdx.map Prod.snd).map (B.nextId + ·) := by
      simp only [fchObj, List.map_map, Function.comp_def, CEdit.id]
    rw [he, List.zipIdx_map_snd]
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_range' (s := 0) (n := ops.length)).imp fun hh => by omega
  have F := submit_facts hsub
  obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core (o := fchObj B ops ag it) I hr hfresh hnd hdeps hsub
  have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
  obtain ⟨I2, s2, hs2, hr2⟩ := FState.sim_land_core I1 hr1 hrun1 hland
  have hrun2 : EStore.Run EStore.init s2 := run_snoc hrun1 (EStore.Step.land _ hs2)
  have hrep : [Record.submit hh, Record.land B.nextChange].foldlM FState.replay
      ({ B with objs := objs } : FState) =
      .ok ({ ({ st2 with objs := objs } : FState) with
        log := B.log ++ [Record.submit hh, Record.land B.nextChange] }) := by
    simp only [List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
      Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
      Option.map_some, FState.land_ol, hland, List.append_assoc, List.singleton_append]
  have hc2 : ∀ c, st2.changes.contains c = st1.changes.contains c := by
    obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hland; intro c; rfl
  have hfr := fgood_frames (fgood_clean G) I G.nodup G.dec (fchObj B ops ag it) rfl
    (fun c => st2.changes.contains c)
    (fun c hc => by rw [hc2, F.changes, Std.HashMap.contains_insert, hc, Bool.or_true])
    (by rw [hc2, F.changes, Std.HashMap.contains_insert]; simp)
  refine ⟨_, _, _, rfl, by simp, FState.load_extend G.load hput hrep, I2.with_ol _ _,
    ⟨s2, hrun2, hr2.with_ol _ _⟩, ((G.shape.submit hsub).land hland).with_ol _ _,
    ((G.sub.submit I hsub).land hland).with_ol _ _, ((G.tkeys.submit hsub).land hland).with_ol _ _,
    hfr.1, hfr.2⟩

theorem fgood_mergeHeads {O L : Bytes} {B B2 : FState} (G : FGood O L B) {ag it : String} {acts : List Action}
    (h : B.doMergeHeads ag it = .ok (B2, acts)) :
    ∃ p recs m, acts = [.append objFile (frame p), .append logFile (writeRecords Codec.bytes recs), say m] ∧
      recs ≠ [] ∧ FGood (O ++ frame p) (L ++ writeRecords Codec.bytes recs) B2 := by
  obtain ⟨s, hrun, hr⟩ := G.ghost
  have I := G.inv
  obtain ⟨hh, objs, st1, st2, hput, hsub, hland⟩ := doMH_ok h
  rw [fdoMH B ag it hput hsub hland] at h
  cases h
  have hcont : B.changes.contains (fmhObj B ag it).id = false := by
    cases hc : B.changes.contains (fmhObj B ag it).id with
    | false => rfl
    | true => exact absurd (I.chg_lt hc) (Nat.lt_irrefl _)
  have hdeps : ∀ d ∈ (fmhObj B ag it).deps, B.changes.contains d = true :=
    fun d hd => I.mainReg d ((FState.mem_frontier B d).1 hd).1
  have F := submit_facts hsub
  obtain ⟨I1, s1, hs1, hr1⟩ := sim_submit_core (o := fmhObj B ag it) I hr (fun e he => absurd he List.not_mem_nil)
    List.nodup_nil hdeps hsub
  have hrun1 : EStore.Run EStore.init s1 := run_snoc hrun (EStore.Step.submit _ hs1)
  obtain ⟨I2, s2, hs2, hr2⟩ := FState.sim_land_core I1 hr1 hrun1 hland
  have hrun2 : EStore.Run EStore.init s2 := run_snoc hrun1 (EStore.Step.land _ hs2)
  have hrep : [Record.submit hh, Record.land B.nextChange].foldlM FState.replay
      ({ B with objs := objs } : FState) =
      .ok ({ ({ st2 with objs := objs } : FState) with
        log := B.log ++ [Record.submit hh, Record.land B.nextChange] }) := by
    simp only [List.foldlM_cons, List.foldlM_nil, FState.replay, bind,
      Except.bind, pure, Except.pure, FObjs.getObj_putObj cobjC hput, FState.submit_objs, hsub,
      Option.map_some, FState.land_ol, hland, List.append_assoc, List.singleton_append]
  have hc2 : ∀ c, st2.changes.contains c = st1.changes.contains c := by
    obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hland; intro c; rfl
  have hfr := fgood_frames (fgood_clean G) I G.nodup G.dec (fmhObj B ag it) rfl
    (fun c => st2.changes.contains c)
    (fun c hc => by rw [hc2, F.changes, Std.HashMap.contains_insert, hc, Bool.or_true])
    (by rw [hc2, F.changes, Std.HashMap.contains_insert]; simp)
  refine ⟨_, _, _, rfl, by simp, FState.load_extend G.load hput hrep, I2.with_ol _ _,
    ⟨s2, hrun2, hr2.with_ol _ _⟩, ((G.shape.submit hsub).land hland).with_ol _ _,
    ((G.sub.submit I hsub).land hland).with_ol _ _, ((G.tkeys.submit hsub).land hland).with_ol _ _,
    hfr.1, hfr.2⟩

end Mochi.Impl.Fast
