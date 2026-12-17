import Mochi.Remote.PlanTabI
import Mochi.Hot.TwinCut

/-! Reuse the post-snapshot state instead of serializing and replaying it. -/
namespace Mochi.Impl.Agent.ResolvePost
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

theorem frames_one (b : Bytes) : frames [b] = frame b := by simp [frames]

theorem unframe_frames (xs : List Bytes) : unframeExact (frames xs) = some xs := by
  simp [unframeExact, readLog_frames]

theorem after_framed (st : FState) (xs ys : List Bytes) (m : String) :
    afterOn st [.append objFile (frames xs), .append logFile (frames ys), say m] =
      some (st.extend xs ys) := by
  simp [afterOn, appendsOnly, appendedTo, say, objFile, logFile, unframe_frames]

theorem extend_submit {st st1 : FState} {o : CObj} {h : Cli.Hash} {objs : FObjs}
    (hp : st.objs.putObj cobjC o = some (h, objs))
    (hs : ({st with objs} : FState).submit o = some st1) :
    st.extend [cobjC.enc o] [(Record.codec Codec.bytes).enc (.submit h)] =
      .ok {st1 with log := st.log ++ [.submit h]} := by
  have hp2 : FObjs.put (cobjC.enc o) st.objs = some (h, objs) := hp
  simp [FState.extend, hp2, Codec.decode_encode, pure, Except.pure, bind, Except.bind,
    FState.replay, FObjs.getObj_putObj cobjC hp, hs]

theorem extend_submit_land {st st1 st2 : FState} {o : CObj} {h : Cli.Hash} {objs : FObjs}
    (hp : st.objs.putObj cobjC o = some (h, objs))
    (hs : ({st with objs} : FState).submit o = some st1)
    (hl : st1.land o.id = some st2) :
    st.extend [cobjC.enc o] (([.submit h, .land o.id] : List (Record Cli.Hash)).map
      (Record.codec Codec.bytes).enc) =
      .ok {st2 with log := st.log ++ [.submit h, .land o.id]} := by
  have hp2 : FObjs.put (cobjC.enc o) st.objs = some (h, objs) := hp
  simp [FState.extend, hp2, Codec.decode_encode, pure, Except.pure, bind, Except.bind,
    FState.replay, FObjs.getObj_putObj cobjC hp, hs, FState.land_ol, hl, land_objs hl, List.append_assoc]

theorem snapshot_afterB {st s : FState} (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) {acts : List Action}
    (h : st.doSnapshotB W on ag it rd = .ok (s, acts)) :
    afterOn st acts = some (.ok s) := by
  cases on with
  | none =>
    let o := st.headView.snapshotB W st.nextChange st.frontier ⟨ag, it⟩ st.nextId rd
    cases hp : st.objs.putObj cobjC o with
    | none => simp [FState.doSnapshotB, o, hp] at h
    | some p =>
      obtain ⟨hh, objs⟩ := p
      cases hs : ({st with objs} : FState).submit o with
      | none => simp [FState.doSnapshotB, o, hp, hs] at h
      | some st1 =>
        dsimp only [o] at hp hs
        cases hl : st1.land st.nextChange with
        | none => simp [FState.doSnapshotB, o, hp, hs, hl, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        | some st2 =>
          simp only [FState.doSnapshotB, bind, Except.bind, pure, Except.pure,
            Option.isNone_none, ↓reduceIte, hp, hs, hl, List.singleton_append, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have he := extend_submit_land hp hs hl
          rw [← frames_one]
          unfold writeRecords
          rw [after_framed]
          exact congrArg some he
  | some i =>
    by_cases hi : st.mainSet.contains i = true
    · let o := (st.changeView i).snapshotB W st.nextChange [i] ⟨ag, it⟩ st.nextId rd
      cases hp : st.objs.putObj cobjC o with
      | none => simp [FState.doSnapshotB, hi, o, hp] at h
      | some p =>
        obtain ⟨hh, objs⟩ := p
        cases hs : ({st with objs} : FState).submit o with
        | none => simp [FState.doSnapshotB, hi, o, hp, hs] at h
        | some st1 =>
          dsimp only [o] at hp hs
          simp only [FState.doSnapshotB, hi, ↓reduceIte, bind, Except.bind, pure, Except.pure,
            Option.isNone_some, Bool.false_eq_true, hp, hs, List.append_nil, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have he := extend_submit hp hs
          rw [← frames_one]
          unfold writeRecords
          rw [after_framed]
          exact congrArg some he
    · simp [FState.doSnapshotB, hi, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h


theorem extend_land_append {st st1 : FState} (xs ys : List Bytes) (cid : ChangeId)
    (he : st.extend xs ys = .ok st1) :
    st.extend xs (ys ++ [(Record.codec Codec.bytes).enc (.land cid)]) =
      st1.extend [] [(Record.codec Codec.bytes).enc (.land cid)] := by
  cases hx : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs with
  | none => simp [FState.extend, hx] at he
  | some os =>
    cases hy : ys.mapM (Record.codec Codec.bytes).decode with
    | none => simp [FState.extend, hx, hy] at he
    | some rs =>
      simp only [FState.extend, hx, hy, bind, Except.bind] at he
      simp [FState.extend, hx, List.mapM_append, hy, Codec.decode_encode,
        List.foldlM_append, he, bind, Except.bind, pure, Except.pure]

theorem appended_append (f : String) (as bs : List Action) :
    appendedTo f (as ++ bs) = appendedTo f as ++ appendedTo f bs := by
  simp [appendedTo, List.filterMap_append, List.flatten_append]

theorem appended_noOut (f : String) (json : Bool) (acts : List Action) :
    appendedTo f (noOut json acts) = appendedTo f acts := by
  cases json with
  | false => rfl
  | true =>
    induction acts with
    | nil => rfl
    | cons a acts ih =>
      cases a <;> simp_all [noOut, appendedTo, List.filterMap_cons]
      split <;> simp_all

theorem extend_after {st st2 : FState} {acts : List Action}
    (he : afterOn st acts = some (.ok st2)) :
    st.extend (readLog (appendedTo objFile acts)) (readLog (appendedTo logFile acts)) = .ok st2 := by
  unfold afterOn at he
  split at he
  · cases hx : unframeExact (appendedTo objFile acts) with
    | none => simp [hx] at he
    | some xs =>
      cases hy : unframeExact (appendedTo logFile acts) with
      | none => simp [hx, hy] at he
      | some ys =>
        simp only [hx, hy, Option.some.injEq] at he
        rw [← unframeExact_some hx, ← unframeExact_some hy, readLog_frames, readLog_frames]
        exact he
  · simp at he

theorem extend_noOut_append {st st2 : FState} {sa ta : List Action} (json : Bool)
    (he : afterOn st sa = some (.ok st2))
    (ho : appendedTo objFile ta = []) (hl : appendedTo logFile ta = []) :
    st.extend (readLog (appendedTo objFile (noOut json sa ++ ta)))
      (readLog (appendedTo logFile (noOut json sa ++ ta))) = .ok st2 := by
  simp only [appended_append, appended_noOut, ho, hl, List.append_nil]
  exact extend_after he

theorem after_land_append {st st1 : FState} {acts : List Action}
    (he : afterOn st acts = some (.ok st1)) (cid : ChangeId) (m : String) :
    afterOn st (acts ++ [.append logFile (writeRecords Codec.bytes [.land cid]), say m]) =
      some (st1.extend [] [(Record.codec Codec.bytes).enc (.land cid)]) := by
  unfold afterOn at he
  split at he
  · next ha =>
    cases hx : unframeExact (appendedTo objFile acts) with
    | none => simp [hx] at he
    | some xs =>
      cases hy : unframeExact (appendedTo logFile acts) with
      | none => simp [hx, hy] at he
      | some ys =>
        simp only [hx, hy, Option.some.injEq] at he
        have hxo := unframeExact_some hx
        have hyo := unframeExact_some hy
        have ho : appendedTo objFile (acts ++ [.append logFile
            (writeRecords Codec.bytes [.land cid]), say m]) = frames xs := by
          rw [appended_append, ← hxo]
          simp [appendedTo, say, objFile, logFile]
        have hl : appendedTo logFile (acts ++ [.append logFile
            (writeRecords Codec.bytes [.land cid]), say m]) =
            frames (ys ++ [(Record.codec Codec.bytes).enc (.land cid)]) := by
          rw [appended_append, ← hyo]
          simp [appendedTo, say, writeRecords, frames, List.flatMap_append]
        have ha2 : appendsOnly (acts ++ [.append logFile
            (writeRecords Codec.bytes [.land cid]), say m]) = true := by
          simpa [appendsOnly, say] using ha
        simp only [afterOn, ha2, ↓reduceIte, ho, hl, unframe_frames]
        exact congrArg some (extend_land_append xs ys cid he)
  · simp at he


theorem after_err_append (st : FState) (acts : List Action) (e : String) :
    afterOn st (acts ++ [.err e]) = afterOn st acts := by
  simp [afterOn, appendsOnly, appended_append, appendedTo]

def mergeResult (st : FState) (cid : ChangeId) : List Action × FState :=
  match st.land cid with
  | some st2 => ([.append logFile (writeRecords Codec.bytes [.land cid]), say s!"change {cid} landed\n"],
      {st2 with log := st.log ++ [.land cid]})
  | none => ([.err s!"cannot land change {cid}\n"], st)

theorem mergeResult_acts (st : FState) (cid : ChangeId) :
    (mergeResult st cid).1 = mergeOn st cid := by
  unfold mergeResult mergeOn
  cases st.land cid <;> rfl

theorem mergeResult_after {st st1 : FState} {acts : List Action}
    (he : afterOn st acts = some (.ok st1)) (cid : ChangeId) :
    afterOn st (acts ++ (mergeResult st1 cid).1) = some (.ok (mergeResult st1 cid).2) := by
  unfold mergeResult
  cases hl : st1.land cid with
  | none => simpa [after_err_append] using he
  | some st2 =>
    rw [after_land_append he]
    simp [FState.extend, FState.replay, Codec.decode_encode, hl,
      bind, Except.bind, pure, Except.pure]

/-- Keep the state returned by the snapshot and merge, beside their exact
actions. Failure retains the original error actions. -/
def landResult (st : FState) (files : WorkspaceB) (ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action × Option FState :=
  if !wfB (mkWorkspaceB files).paths then ([.err "the directory is not a valid workspace\n"], none) else
  match st.doSnapshotB (mkWorkspaceB files) on ag it rd with
  | .error e => ([.err (e ++ "\n")], none)
  | .ok (st1, acts) =>
    if on.isSome then
      let merged := mergeResult st1 cid
      (acts ++ merged.1, some merged.2)
    else (acts, some st1)

theorem snap_success (st : FState) (files : WorkspaceB) (ag it : String)
    (rd : List (List String)) (on : Option ChangeId) {st1 : FState} {acts : List Action}
    (hs : st.doSnapshotB (mkWorkspaceB files) on ag it rd = .ok (st1, acts)) :
    snapAppends acts = true := by
  rw [doSnapshotB_eq] at hs
  obtain ⟨b, recs, m, rfl, _⟩ := Mochi.Impl.Fast.doSnapshot_shape hs
  rfl

theorem landResult_acts (o l : Thunk Bytes) (st : FState) (files : WorkspaceB)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    (landResult st files ag it rd on cid).1 = landStoreOnKB o l st files dir ag it rd on cid := by
  unfold landResult landStoreOnKB snapOnB
  split
  · rfl
  · cases hs : st.doSnapshotB (mkWorkspaceB files) on ag it rd with
    | error e => rfl
    | ok r =>
      obtain ⟨st1, acts⟩ := r
      simp only [snap_success st files ag it rd on hs, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, snapshot_afterB _ _ _ _ _ hs, mergeResult_acts]
      split <;> simp only [List.append_nil]

theorem landResult_after {st : FState} (files : WorkspaceB) (ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    {acts : List Action} {st2 : FState}
    (hr : landResult st files ag it rd on cid = (acts, some st2)) :
    afterOn st acts = some (.ok st2) := by
  unfold landResult at hr
  split at hr
  · cases hr
  · cases hs : st.doSnapshotB (mkWorkspaceB files) on ag it rd with
    | error e => simp [hs] at hr
    | ok r =>
      obtain ⟨st1, as⟩ := r
      rw [hs] at hr
      have he := snapshot_afterB _ _ _ _ _ hs
      dsimp only at hr
      by_cases ho : on.isSome = true
      · simp only [ho, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact mergeResult_after he cid
      · simp only [ho, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact he


/-- Landing's reply consumes the state already computed by snapshot/merge.
Only failure paths defer to the existing handler. -/
def withLand (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Extra)
    (pr : WorkspaceB × List (List String × String)) : List Action :=
  let (sa, post) := landResult st pr.1 ag it rd on cid
  match post with
  | none => landWithOnHKB inp json ws o l st dir ag it rd on cid extra pr
  | some st2 =>
    if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
    noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)

theorem withLand_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Extra)
    (pr : WorkspaceB × List (List String × String)) :
    withLand inp json ws o l st dir ag it rd on cid extra pr =
      landWithOnHKB inp json ws o l st dir ag it rd on cid extra pr := by
  unfold withLand
  cases hr : landResult st pr.1 ag it rd on cid with
  | mk sa post =>
    cases post with
    | none => rfl
    | some st2 =>
      have he := landResult_acts o l st pr.1 dir ag it rd on cid
      rw [hr] at he
      dsimp only at he
      have ha := landResult_after pr.1 ag it rd on cid hr
      unfold landWithOnHKB
      simp only [← he, ha]

def checked (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Extra) : List Action :=
  let pr := p4OnB st files on
  let acts := withLand inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWB st3 (preHint2 st st3 cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem checked_eq (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Extra) :
    checked inp files json ws o l st dir ag it rd b on cid extra =
      landCheckedOnHKB inp files json ws o l st dir ag it rd b on cid extra := by
  unfold checked landCheckedOnHKB
  simp only [withLand_eq]
  rfl

#print axioms snapshot_afterB
#print axioms checked_eq


end Mochi.Impl.Agent.ResolvePost
