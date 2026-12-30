import Mochi.Impl.Fast.Proof.CkptRun

/-!
# A command after a checkpointed load

`bodyC_ok`: on a state related to the full load of `FGood` files, a command
emits `Fast.run`'s actions, grows the files into `FGood` files, and writes
only checkpoints for them.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.TreeK Mochi.Impl.LinesS Mochi.Impl.Cli

/-- The outcome of a command on `FGood` files `O`, `L`. -/
def StepOK (O L : Bytes) (acts : List CAct) : Prop :=
  ∃ ps rs B', (⟨O, L⟩ : Disk).performAll (actsOf acts) = ⟨O ++ frames ps, L ++ writeRecords Codec.bytes rs⟩ ∧
    (rs = [] → ps = []) ∧ FGood (O ++ frames ps) (L ++ writeRecords Codec.bytes rs) B' ∧
    ∀ h ∈ headsIn acts, CkInv (O ++ frames ps) (L ++ writeRecords Codec.bytes rs) h

theorem frames_nil : frames [] = [] := rfl
theorem writeRecords_nil : writeRecords Codec.bytes ([] : List (Record Cli.Hash)) = [] := rfl

theorem quiet_ok {O L : Bytes} {B : FState} (G : FGood O L B) (l : List Action) (hq : ∀ a ∈ l, a.quiet = true) :
    StepOK O L (l.map .act) := by
  refine ⟨[], [], B, ?_, fun _ => rfl, ?_, ?_⟩
  · rw [actsOf_map, performAll_quiet _ _ hq, frames_nil, writeRecords_nil, List.append_nil, List.append_nil]
  · rw [frames_nil, writeRecords_nil, List.append_nil, List.append_nil]; exact G
  · rw [headsIn_map]; intro h hh; cases hh

theorem err_quiet (e : String) : ∀ a ∈ [Action.err e], a.quiet = true := by
  intro a ha; simp at ha; subst ha; rfl

theorem new_head {O L : Bytes} {A B : FState} (G : FGood O L B) (R : FState.CkRel A B) {lf : Bytes}
    (hlf : lf <:+ L) : CkInv O L (frame (ckptC.enc (A.toCkpt O.length L.length lf))) :=
  .inr ⟨_, readCkpt_frame _, O, L, B, [], [], by rw [frames_nil, List.append_nil],
    by rw [writeRecords_nil, List.append_nil], rfl, rfl, hlf, fun _ => rfl, G, toCkpt_good R _ _ _⟩

theorem lastFrameOf_suffix (ps : List Bytes) : lastFrameOf (frames ps) <:+ frames ps := by
  unfold lastFrameOf
  rw [readFrames_frames]
  show (ps.getLast?.map frame).getD [] <:+ _
  cases h : ps.getLast? with
  | none => exact List.nil_suffix
  | some p =>
    have hps : ps = ps.dropLast ++ [p] := by
      have := List.dropLast_concat_getLast (l := ps) (by intro he; subst he; cases h)
      rw [(List.getLast_eq_iff_getLast?_eq_some _).2 h] at this; exact this.symm
    rw [hps, frames_append]
    exact ⟨frames ps.dropLast, by simp [frames]⟩

theorem lastFrameOf_rec (L : Bytes) (rs : List (Record Cli.Hash)) :
    lastFrameOf (writeRecords Codec.bytes rs) <:+ L ++ writeRecords Codec.bytes rs :=
  (lastFrameOf_suffix _).trans (List.suffix_append _ _)

theorem CkRel.log_right {A B : FState} (R : FState.CkRel A B) (l : List (Record Cli.Hash)) :
    FState.CkRel A { B with log := l } :=
  ⟨R.env, R.treeOps, R.treeIds, R.lineOps, R.storeOrder, R.nextId, R.nextChange, R.changes, R.texts,
    R.main, R.mainSet, R.headIs, R.head, R.snap, R.objs⟩

theorem appended_snap (x y : Bytes) (m : String) :
    appended objFile [.append objFile x, .append logFile y, say m] = x ∧
      appended logFile [.append objFile x, .append logFile y, say m] = y := by
  simp [appended, say, objFile_ne_logFile, show (objFile = logFile) = False by simp [objFile, logFile]]

/-- A successful snapshot. -/
theorem snap_ok {O L : Bytes} {B A' B' : FState} (G : FGood O L B) {W : Workspace} {on : Option ChangeId}
    {ag it : String} {acts : List Action} (hB : B.doSnapshot W on ag it rd = .ok (B', acts)) (R' : FState.CkRel A' B')
    (q : Nat) :
    StepOK O L (acts.map .act ++ ckptActs q A' (O.length + (appended objFile acts).length)
      (L.length + (appended logFile acts).length) (lastFrameOf (appended logFile acts))) := by
  obtain ⟨p0, recs, m, rfl, hne, G'⟩ := fgood_snap G hB
  obtain ⟨e1, e2⟩ := appended_snap (frame p0) (writeRecords Codec.bytes recs) m
  rw [e1, e2]
  have hf : frames [p0] = frame p0 := by simp [frames]
  refine ⟨[p0], recs, B', ?_, fun h => absurd h hne, by rw [hf]; exact G', ?_⟩
  · rw [actsOf_append, actsOf_map, actsOf_ckpt, List.append_nil, performAll_snap, hf]
  · rw [headsIn_append, headsIn_map, List.nil_append, hf]
    intro h hh
    rw [headsIn_ckpt _ _ _ _ _ h hh, ← List.length_append, ← List.length_append]
    exact new_head G' R' (lastFrameOf_rec _ _)

theorem snap_okM {O L : Bytes} {B A' B' : FState} (G : FGood O L B) {W : Workspace} {on : Option ChangeId}
    {ag it : String} {ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {acts : List Action} (hB : B.doSnapshotFolded W on ag it rd ms = .ok (B', acts)) (R' : FState.CkRel A' B')
    (q : Nat) :
    StepOK O L (acts.map .act ++ ckptActs q A' (O.length + (appended objFile acts).length)
      (L.length + (appended logFile acts).length) (lastFrameOf (appended logFile acts))) := by
  obtain ⟨p0, recs, m, rfl, hne, G'⟩ := fgood_snapM G hB
  obtain ⟨e1, e2⟩ := appended_snap (frame p0) (writeRecords Codec.bytes recs) m
  rw [e1, e2]
  have hf : frames [p0] = frame p0 := by simp [frames]
  refine ⟨[p0], recs, B', ?_, fun h => absurd h hne, by rw [hf]; exact G', ?_⟩
  · rw [actsOf_append, actsOf_map, actsOf_ckpt, List.append_nil, performAll_snap, hf]
  · rw [headsIn_append, headsIn_map, List.nil_append, hf]
    intro h hh
    rw [headsIn_ckpt _ _ _ _ _ h hh, ← List.length_append, ← List.length_append]
    exact new_head G' R' (lastFrameOf_rec _ _)

/-- A successful `merge-heads`. -/
theorem mh_ok {O L : Bytes} {B B' : FState} (G : FGood O L B) {ag it : String} {acts : List Action}
    (hB : B.doMergeHeads ag it = .ok (B', acts)) (q : Nat) :
    StepOK O L (acts.map .act ++ ckptActs q B' (O.length + (appended objFile acts).length)
      (L.length + (appended logFile acts).length) (lastFrameOf (appended logFile acts))) := by
  obtain ⟨p0, recs, m, rfl, hne, G'⟩ := fgood_mergeHeads G hB
  obtain ⟨e1, e2⟩ := appended_snap (frame p0) (writeRecords Codec.bytes recs) m
  rw [e1, e2]
  have hf : frames [p0] = frame p0 := by simp [frames]
  refine ⟨[p0], recs, B', ?_, fun h => absurd h hne, by rw [hf]; exact G', ?_⟩
  · rw [actsOf_append, actsOf_map, actsOf_ckpt, List.append_nil, performAll_snap, hf]
  · rw [headsIn_append, headsIn_map, List.nil_append, hf]
    intro h hh
    rw [headsIn_ckpt _ _ _ _ _ h hh, ← List.length_append, ← List.length_append]
    exact new_head G' (FState.CkRel.refl _) (lastFrameOf_rec _ _)

/-- The same for a mode change (C27-R-modes-land). -/
theorem ch_ok {O L : Bytes} {B B' : FState} (G : FGood O L B)
    {ops : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)} {ag it : String}
    {acts : List Action} (hB : B.doChmods ops ag it = .ok (B', acts)) (q : Nat) :
    StepOK O L (acts.map .act ++ ckptActs q B' (O.length + (appended objFile acts).length)
      (L.length + (appended logFile acts).length) (lastFrameOf (appended logFile acts))) := by
  obtain ⟨p0, recs, m, rfl, hne, G'⟩ := fgood_chmods G hB
  obtain ⟨e1, e2⟩ := appended_snap (frame p0) (writeRecords Codec.bytes recs) m
  rw [e1, e2]
  have hf : frames [p0] = frame p0 := by simp [frames]
  refine ⟨[p0], recs, B', ?_, fun h => absurd h hne, by rw [hf]; exact G', ?_⟩
  · rw [actsOf_append, actsOf_map, actsOf_ckpt, List.append_nil, performAll_snap, hf]
  · rw [headsIn_append, headsIn_map, List.nil_append, hf]
    intro h hh
    rw [headsIn_ckpt _ _ _ _ _ h hh, ← List.length_append, ← List.length_append]
    exact new_head G' (FState.CkRel.refl _) (lastFrameOf_rec _ _)

theorem bodyC_ok {O L : Bytes} {A B : FState} (G : FGood O L B) (R : FState.CkRel A B) {c : Cmd}
    (hc : c ≠ .recover) (hi : c ≠ .init) (hA : needsFull c = true → A = B) files (p : Nat) :
    actsOf (bodyC c files A O.length p L) = Fast.run c O L files ∧ StepOK O L (bodyC c files A O.length p L) := by
  cases c with
  | init => exact absurd rfl hi
  | recover => exact absurd rfl hc
  | log =>
    have ef : Fast.run .log O L files = B.showLog := by simp only [Fast.run, G.load]
    have eb : bodyC .log files A O.length p L = A.showLog.map .act := rfl
    rw [ef, eb, actsOf_map, R.showLog]
    exact ⟨rfl, quiet_ok G _ (fshowLog_quiet B)⟩
  | «show» at_ q =>
    cases at_ with
    | none =>
      have ef : Fast.run (.show none q) O L files = FState.showView B.headView q := by simp only [Fast.run, G.load]
      have eb : bodyC (.show none q) files A O.length p L = (FState.showView A.headView q).map .act := rfl
      rw [ef, eb, actsOf_map, R.headView.showView]
      exact ⟨rfl, quiet_ok G _ (fshowView_quiet _ _)⟩
    | some i =>
      have hAB := hA rfl
      subst hAB
      have ef : Fast.run (.show (some i) q) O L files =
          if A.mainSet.contains i then FState.showView (A.changeView i) q
          else [.err s!"change {i} has not landed\n"] := by simp only [Fast.run, G.load]
      have eb : bodyC (.show (some i) q) files A O.length p L =
          if A.mainSet.contains i then (FState.showView (A.changeView i) q).map .act
          else [.act (.err s!"change {i} has not landed\n")] := rfl
      rw [ef, eb]
      by_cases h : A.mainSet.contains i = true
      · rw [if_pos h, if_pos h, actsOf_map]
        exact ⟨rfl, quiet_ok G _ (fshowView_quiet _ _)⟩
      · rw [if_neg h, if_neg h]
        exact ⟨rfl, quiet_ok G _ (err_quiet _)⟩
  | mergeHeads ag it =>
    have hAB := hA rfl
    subst hAB
    have ef : Fast.run (.mergeHeads ag it) O L files = match A.doMergeHeads ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Fast.run, G.load]; try rfl
    have eb : bodyC (.mergeHeads ag it) files A O.length p L = match A.doMergeHeads ag it with
        | .ok (st', acts) => acts.map .act ++
            ckptActs (p + 2) st' (O.length + (appended objFile acts).length) (L.length + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))] := rfl
    rw [ef, eb]
    cases hB : A.doMergeHeads ag it with
    | error e => exact ⟨rfl, quiet_ok G [.err (e ++ "\n")] (err_quiet _)⟩
    | ok r =>
      obtain ⟨A', acts⟩ := r
      exact ⟨by simp only; rw [actsOf_append, actsOf_map, actsOf_ckpt, List.append_nil], mh_ok G hB _⟩
  | chmods ag it ops =>
    have hAB := hA rfl
    subst hAB
    have ef : Fast.run (.chmods ag it ops) O L files = match A.doChmods ops ag it with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Fast.run, G.load]; try rfl
    have eb : bodyC (.chmods ag it ops) files A O.length p L = match A.doChmods ops ag it with
        | .ok (st', acts) => acts.map .act ++
            ckptActs (p + 2) st' (O.length + (appended objFile acts).length) (L.length + (appended logFile acts).length)
              (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))] := rfl
    rw [ef, eb]
    cases hB : A.doChmods ops ag it with
    | error e => exact ⟨rfl, quiet_ok G [.err (e ++ "\n")] (err_quiet _)⟩
    | ok r =>
      obtain ⟨A', acts⟩ := r
      exact ⟨by simp only; rw [actsOf_append, actsOf_map, actsOf_ckpt, List.append_nil], ch_ok G hB _⟩
  | merge c' =>
    have ef : Fast.run (.merge c') O L files = match B.land c' with
        | some _ => [.append logFile (writeRecords Codec.bytes [.land c']), say s!"change {c'} landed\n"]
        | none => [.err s!"cannot land change {c'}\n"] := by
      simp only [Fast.run, G.load]; try rfl
    have eb : bodyC (.merge c') files A O.length p L = match A.land c' with
        | some st' =>
          [.act (.append logFile (writeRecords Codec.bytes [.land c'])), .act (say s!"change {c'} landed\n")] ++
            ckptActs (p + 1) st' O.length (L.length + (writeRecords Codec.bytes [.land c']).length)
              (lastFrameOf (writeRecords Codec.bytes [.land c']))
        | none => [.act (.err s!"cannot land change {c'}\n")] := rfl
    rw [ef, eb]
    cases hB : B.land c' with
    | none =>
      rw [R.land_none hB]
      exact ⟨rfl, quiet_ok G [.err s!"cannot land change {c'}\n"] (err_quiet _)⟩
    | some B2 =>
      obtain ⟨A2, hA2, R2⟩ := R.land hB
      rw [hA2]
      refine ⟨by rw [actsOf_append, actsOf_ckpt, List.append_nil]; rfl, ?_⟩
      unfold StepOK
      refine ⟨[], [.land c'], { B2 with log := B.log ++ [.land c'] }, ?_, by intro h; simp at h, ?_, ?_⟩
      · rw [actsOf_append, actsOf_ckpt, List.append_nil, frames_nil, List.append_nil]
        exact performAll_log _ _ _
      · rw [frames_nil, List.append_nil]; exact fgood_merge G hB
      · rw [headsIn_append, frames_nil, List.append_nil]
        intro h hh
        simp only [headsIn, List.filterMap_cons, List.filterMap_nil, List.nil_append] at hh
        rw [headsIn_ckpt _ _ _ _ _ h hh, ← List.length_append]
        exact new_head (fgood_merge G hB) (CkRel.log_right R2 _) (lastFrameOf_rec _ _)
  | snapshot dir on ag it rd =>
    have ef : Fast.run (.snapshot dir on ag it rd) O L files =
        if !wfB (mkWorkspace files) then [.err "the directory is not a valid workspace\n"] else
        match B.doSnapshot (mkWorkspace files) on ag it rd with
        | .ok (_, acts) => acts
        | .error e => [.err (e ++ "\n")] := by
      simp only [Fast.run, G.load]; try rfl
    have eb : bodyC (.snapshot dir on ag it rd) files A O.length p L =
        if !wfB (mkWorkspace files) then [.act (.err "the directory is not a valid workspace\n")] else
        match A.doSnapshot (mkWorkspace files) on ag it rd with
        | .ok (st', acts) => acts.map .act ++
            ckptActs (p + (if on.isNone then 2 else 1)) st'
              (O.length + (appended objFile acts).length) (L.length + (appended logFile acts).length)
                  (lastFrameOf (appended logFile acts))
        | .error e => [.act (.err (e ++ "\n"))] := rfl
    rw [ef, eb]
    by_cases hw : wfB (mkWorkspace files) = true
    · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have main : ∀ A B : FState, FGood O L B → (∃ e, A.doSnapshot (mkWorkspace files) on ag it rd = .error e ∧
          B.doSnapshot (mkWorkspace files) on ag it rd = .error e) ∨
          (∃ A' B' acts, A.doSnapshot (mkWorkspace files) on ag it rd = .ok (A', acts) ∧
            B.doSnapshot (mkWorkspace files) on ag it rd = .ok (B', acts) ∧ FState.CkRel A' B') →
          actsOf (match A.doSnapshot (mkWorkspace files) on ag it rd with
            | .ok (st', acts) => acts.map .act ++
                ckptActs (p + (if on.isNone then 2 else 1)) st'
                  (O.length + (appended objFile acts).length) (L.length + (appended logFile acts).length)
                  (lastFrameOf (appended logFile acts))
            | .error e => [.act (.err (e ++ "\n"))]) =
            (match B.doSnapshot (mkWorkspace files) on ag it rd with
            | .ok (_, acts) => acts
            | .error e => [.err (e ++ "\n")]) ∧
          StepOK O L (match A.doSnapshot (mkWorkspace files) on ag it rd with
            | .ok (st', acts) => acts.map .act ++
                ckptActs (p + (if on.isNone then 2 else 1)) st'
                  (O.length + (appended objFile acts).length) (L.length + (appended logFile acts).length)
                  (lastFrameOf (appended logFile acts))
            | .error e => [.act (.err (e ++ "\n"))]) := by
        intro A B G h
        rcases h with ⟨e, h1, h2⟩ | ⟨A', B', acts, h1, h2, R'⟩
        · rw [h1, h2]
          exact ⟨rfl, quiet_ok G [.err (e ++ "\n")] (err_quiet _)⟩
        · rw [h1, h2]
          simp only
          refine ⟨by rw [actsOf_append, actsOf_map, actsOf_ckpt, List.append_nil], snap_ok G h2 R' _⟩
      cases on with
      | none => exact main A B G (R.doSnap (mkWorkspace files) ag it G.inv)
      | some i =>
        have hAB := hA rfl
        subst hAB
        refine main A A G ?_
        cases h : A.doSnapshot (mkWorkspace files) (some i) ag it rd with
        | error e => exact .inl ⟨e, rfl, rfl⟩
        | ok r => exact .inr ⟨r.1, r.1, r.2, rfl, rfl, FState.CkRel.refl _⟩
    · simp only [hw, Bool.not_false, ↓reduceIte]
      exact ⟨rfl, quiet_ok G _ (err_quiet _)⟩
end Mochi.Impl.Fast
