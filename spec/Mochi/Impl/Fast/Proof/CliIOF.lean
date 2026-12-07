import Mochi.Impl.Fast.Proof.CliSnapSim

/-!
# Loading the fast repository files

`Fast.FState.load` after an append, as `Proof/CliIO.lean` shows for the
reference `load`: frames survive appends, and replaying the log over a larger
object store gives the same state.
-/

namespace Mochi.Impl.Fast

open Mochi.Impl Mochi.Impl.Codec Mochi.Impl.Cli

namespace FState

theorem submit_objs (st : FState) (o : CObj) (Y : FObjs) :
    ({ st with objs := Y } : FState).submit o = (st.submit o).map ({ · with objs := Y }) := by
  by_cases h : st.changes.contains o.id = true
  · simp [FState.submit, h]
  · simp only [FState.submit, h, Bool.false_eq_true, ite_false, Option.map_some]

theorem applyOwn_objs (st : FState) (Y : FObjs) (i : ChangeId) (p : Path) (X : FRC) :
    ({ st with objs := Y } : FState).applyOwn i p X = st.applyOwn i p X := by
  cases p <;> rfl

theorem mergeSnaps_objs (st : FState) (Y : FObjs) (p : Path) :
    ∀ ds, ({ st with objs := Y } : FState).mergeSnaps p ds = st.mergeSnaps p ds
  | [] => rfl
  | [_] => rfl
  | d :: d' :: ds => by
    show FRC.join _ p _ (({ st with objs := Y } : FState).mergeSnaps p (d' :: ds)) = _
    rw [mergeSnaps_objs st Y p (d' :: ds)]; rfl

theorem landMap_objs (st : FState) (Y : FObjs) (i : ChangeId) (deps : List ChangeId) :
    ({ st with objs := Y } : FState).landMap i deps = st.landMap i deps := by
  have hw : ({ st with objs := Y } : FState).writesOf i = st.writesOf i := rfl
  cases deps with
  | nil =>
    simp only [landMap, hw, applyOwn_objs, mergeSnaps_objs]
  | cons d ds =>
    cases ds with
    | nil => simp only [landMap, hw, applyOwn_objs]; rfl
    | cons d' ds => simp only [landMap, hw, applyOwn_objs, mergeSnaps_objs]

theorem landHead_objs (st : FState) (Y : FObjs) (i : ChangeId) (deps : List ChangeId) (m : PMapF) :
    ({ st with objs := Y } : FState).landHead i deps m = st.landHead i deps m := by
  have hh : ({ st with objs := Y } : FState).headApply i = st.headApply i := by
    simp only [headApply, applyOwn_objs]; rfl
  unfold landHead
  simp only [hh]

theorem land_objs (st : FState) (i : ChangeId) (Y : FObjs) :
    ({ st with objs := Y } : FState).land i = (st.land i).map ({ · with objs := Y }) := by
  unfold FState.land
  simp only [landMap_objs, landHead_objs]
  cases st.changes[i]? with
  | none => rfl
  | some o =>
    simp only [bind, Option.bind]
    cases st.mainSet.contains i <;> cases o.deps.all st.mainSet.contains <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Option.map_some,
        Option.map_none] <;> rfl

theorem submit_objs_eq {st s : FState} {o : CObj} (h : st.submit o = some s) : s.objs = st.objs := by
  unfold FState.submit at h
  split at h
  · cases h
  · cases h; rfl

theorem land_objs_eq {st s : FState} {i : ChangeId} (h : st.land i = some s) : s.objs = st.objs := by
  obtain ⟨o, _, _, _, rfl⟩ := land_facts h
  rfl

theorem replay_objs {s t : FState} {r : Record Cli.Hash} (h : s.replay r = .ok t) : t.objs = s.objs := by
  unfold replay at h
  cases r with
  | submit k =>
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · split at h
      · next s' hs => cases h; show s'.objs = s.objs; exact submit_objs_eq hs
      · cases h
    · cases h
  | land c =>
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · next s' hs => cases h; show s'.objs = s.objs; exact land_objs_eq hs
    · cases h

theorem foldlM_replay_objs : ∀ {rs : List (Record Cli.Hash)} {s t : FState},
    rs.foldlM replay s = .ok t → t.objs = s.objs
  | [], s, t, h => by cases h; rfl
  | r :: rs, s, t, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    · next s' hs => rw [foldlM_replay_objs h, replay_objs hs]

theorem replay_ext {s t : FState} {r : Record Cli.Hash} {Y : FObjs} (h : s.replay r = .ok t)
    (he : FObjs.Ext s.objs Y) : ({ s with objs := Y } : FState).replay r = .ok { t with objs := Y } := by
  unfold replay at h ⊢
  cases r with
  | submit k =>
    simp only [bind, Except.bind, pure, Except.pure] at h ⊢
    split at h
    · next o ho =>
      have ho' : Y.getObj cobjC k = some o := by
        unfold FObjs.getObj at ho ⊢
        cases hg : s.objs.get k with
        | none => rw [hg] at ho; cases ho
        | some x => rw [hg] at ho; rw [he k x hg]; exact ho
      rw [ho']
      simp only
      rw [submit_objs]
      split at h
      · next st hst => cases h; simp [hst]
      · next hst => simp [hst] at h
    · cases h
  | land c =>
    simp only [bind, Except.bind, pure, Except.pure] at h ⊢
    rw [land_objs]
    split at h
    · next st hst => cases h; simp [hst]
    · next hst => simp [hst] at h

theorem foldlM_replay_ext : ∀ {rs : List (Record Cli.Hash)} {s t : FState} {Y : FObjs},
    rs.foldlM replay s = .ok t → FObjs.Ext s.objs Y →
      rs.foldlM replay ({ s with objs := Y } : FState) = .ok { t with objs := Y }
  | [], s, t, Y, h, _ => by cases h; rfl
  | r :: rs, s, t, Y, h, he => by
    simp only [List.foldlM_cons, bind, Except.bind] at h ⊢
    split at h
    · cases h
    · next s' hs =>
      rw [replay_ext hs he]
      simp only
      have := foldlM_replay_ext (Y := Y) h (replay_objs hs ▸ he)
      exact this

theorem putF_view (s : FObjs) (b : Bytes) : putF s.view b = (s.putF b).map FObjs.view := by
  unfold putF FObjs.putF
  rw [← FObjs.put_view]
  cases s.put b <;> rfl

/-- Putting frames into a fast store, through the view. -/
theorem foldlM_putF_view : ∀ (ps : List Bytes) (s : FObjs),
    ps.foldlM putF s.view = (ps.foldlM FObjs.putF s).map FObjs.view
  | [], s => rfl
  | b :: ps, s => by
    simp only [List.foldlM_cons, bind, Option.bind, putF_view]
    cases s.putF b with
    | none => rfl
    | some s1 => exact foldlM_putF_view ps s1

theorem load_ok {b1 b2 : Bytes} {st : FState} (h : load b1 b2 = .ok st) :
    ∃ ps rs, readFrames b1 = (ps, []) ∧ ps.foldlM FObjs.putF {} = some st.objs ∧
      readRecords Codec.bytes b2 = (some rs, true) ∧
      rs.foldlM replay { (default : FState) with objs := st.objs } = .ok st := by
  unfold load at h
  rcases hf : readFrames b1 with ⟨ps, t⟩
  rcases hr : readRecords Codec.bytes b2 with ⟨ors, ok⟩
  rw [hf, hr] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases t with
  | cons _ _ => simp [throw, throwThe, MonadExceptOf.throw] at h
  | nil =>
    cases ho : ps.foldlM FObjs.putF {} with
    | none =>
      have : ps.foldlM (fun s b => Option.map (fun x => x.snd) (FObjs.put b s))
        ({} : FObjs) = none := ho
      simp [this, throw, throwThe, MonadExceptOf.throw] at h
    | some os =>
      have : ps.foldlM (fun s b => Option.map (fun x => x.snd) (FObjs.put b s))
        ({} : FObjs) = some os := ho
      simp only [this, List.isEmpty_nil, if_true] at h
      cases ok with
      | false => simp [throw, throwThe, MonadExceptOf.throw] at h
      | true =>
        cases ors with
        | none => simp [throw, throwThe, MonadExceptOf.throw] at h
        | some rs =>
          simp only [if_true] at h
          have hobj := foldlM_replay_objs h
          simp only at hobj
          subst hobj
          exact ⟨ps, rs, rfl, ho, rfl, h⟩

theorem load_of {b1 b2 : Bytes} {ps : List Bytes} {rs : List (Record Cli.Hash)} {os : FObjs}
    {st : FState} (h1 : readFrames b1 = (ps, [])) (h2 : ps.foldlM FObjs.putF {} = some os)
    (h3 : readRecords Codec.bytes b2 = (some rs, true))
    (h4 : rs.foldlM replay { (default : FState) with objs := os } = .ok st) : load b1 b2 = .ok st := by
  unfold load
  have : ps.foldlM (fun s b => Option.map (fun x => x.snd) (FObjs.put b s))
    ({} : FObjs) = some os := h2
  rw [h1, h3]
  simp only [bind, Except.bind, pure, Except.pure, List.isEmpty_nil, if_true, this]
  exact h4

theorem load_extend {b1 b2 p : Bytes} {st st' : FState} {h : Cli.Hash} {objs : FObjs}
    {recs : List (Record Cli.Hash)} (hl : load b1 b2 = .ok st)
    (hp : st.objs.put p = some (h, objs))
    (hr : recs.foldlM replay ({ st with objs := objs } : FState) = .ok st') :
    load (b1 ++ frame p) (b2 ++ writeRecords Codec.bytes recs) = .ok st' := by
  obtain ⟨ps, rs, h1, h2, h3, h4⟩ := load_ok hl
  refine load_of (ps := ps ++ [p]) (rs := rs ++ recs) (os := objs) ?_ ?_
    (readRecords_append_clean _ h3 recs) ?_
  · rw [readFrames_append_clean _ _ (by rw [h1]), h1, readFrames_frame]
  · rw [List.foldlM_append, h2]
    simp [FObjs.putF, hp, bind, Option.bind]
  · rw [List.foldlM_append]
    have he : FObjs.Ext st.objs objs := fun k x hg => FObjs.get_mono hp hg
    have := foldlM_replay_ext (Y := objs) h4 he
    simp only [bind, Except.bind] at this ⊢
    rw [this]
    exact hr

theorem load_extend_log {b1 b2 : Bytes} {st st' : FState} {recs : List (Record Cli.Hash)}
    (hl : load b1 b2 = .ok st) (hr : recs.foldlM replay st = .ok st') :
    load b1 (b2 ++ writeRecords Codec.bytes recs) = .ok st' := by
  obtain ⟨ps, rs, h1, h2, h3, h4⟩ := load_ok hl
  refine load_of h1 h2 (readRecords_append_clean _ h3 recs) ?_
  rw [List.foldlM_append]
  simp only [bind, Except.bind] at h4 ⊢
  rw [h4]
  exact hr

theorem load_congr {b1 b2 c1 c2 : Bytes} (h1 : readFrames b1 = readFrames c1)
    (h2 : readFrames b2 = readFrames c2) : load b1 b2 = load c1 c2 := by
  unfold load readRecords
  rw [h1, h2]

theorem submit_log (st : FState) (o : CObj) (L : List (Record Cli.Hash)) :
    ({ st with log := L } : FState).submit o = (st.submit o).map ({ · with log := L }) := by
  by_cases h : st.changes.contains o.id = true
  · simp [FState.submit, h]
  · simp only [FState.submit, h, Bool.false_eq_true, ite_false, Option.map_some]

theorem applyOwn_log (st : FState) (L : List (Record Cli.Hash)) (i : ChangeId) (p : Path) (X : FRC) :
    ({ st with log := L } : FState).applyOwn i p X = st.applyOwn i p X := by
  cases p <;> rfl

theorem mergeSnaps_log (st : FState) (L : List (Record Cli.Hash)) (p : Path) :
    ∀ ds, ({ st with log := L } : FState).mergeSnaps p ds = st.mergeSnaps p ds
  | [] => rfl
  | [_] => rfl
  | d :: d' :: ds => by
    show FRC.join _ p _ (({ st with log := L } : FState).mergeSnaps p (d' :: ds)) = _
    rw [mergeSnaps_log st L p (d' :: ds)]; rfl

theorem landMap_log (st : FState) (L : List (Record Cli.Hash)) (i : ChangeId) (deps : List ChangeId) :
    ({ st with log := L } : FState).landMap i deps = st.landMap i deps := by
  have hw : ({ st with log := L } : FState).writesOf i = st.writesOf i := rfl
  cases deps with
  | nil =>
    simp only [landMap, hw, applyOwn_log, mergeSnaps_log]
  | cons d ds =>
    cases ds with
    | nil => simp only [landMap, hw, applyOwn_log]; rfl
    | cons d' ds => simp only [landMap, hw, applyOwn_log, mergeSnaps_log]

theorem landHead_log (st : FState) (L : List (Record Cli.Hash)) (i : ChangeId) (deps : List ChangeId) (m : PMapF) :
    ({ st with log := L } : FState).landHead i deps m = st.landHead i deps m := by
  have hh : ({ st with log := L } : FState).headApply i = st.headApply i := by
    simp only [headApply, applyOwn_log]; rfl
  unfold landHead
  simp only [hh]

theorem land_log (st : FState) (i : ChangeId) (L : List (Record Cli.Hash)) :
    ({ st with log := L } : FState).land i = (st.land i).map ({ · with log := L }) := by
  unfold FState.land
  simp only [landMap_log, landHead_log]
  cases st.changes[i]? with
  | none => rfl
  | some o =>
    simp only [bind, Option.bind]
    cases st.mainSet.contains i <;> cases o.deps.all st.mainSet.contains <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Option.map_some,
        Option.map_none] <;> rfl

theorem Inv.with_ol {st : FState} (h : st.Inv) (Y : FObjs) (L : List (Record Cli.Hash)) :
    ({ st with objs := Y, log := L } : FState).Inv :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16, h.17, h.18, h.19,
   h.20, h.21, h.22, h.23, h.24, h.25, h.26, h.27, h.28, h.29, h.30, h.31⟩

theorem SRel.with_ol {st : FState} {s : EStore} (h : st.SRel s) (Y : FObjs)
    (L : List (Record Cli.Hash)) : ({ st with objs := Y, log := L } : FState).SRel s :=
  ⟨h.1, h.2, h.3, h.4⟩

theorem submit_some {st : FState} {o : CObj} (h : st.changes.contains o.id = false) :
    ∃ st', st.submit o = some st' := by
  unfold FState.submit
  rw [if_neg (by simp [h])]
  exact ⟨_, rfl⟩

theorem land_some {st : FState} {i : ChangeId} {o : CObj} (hc : st.changes[i]? = some o)
    (hm : st.mainSet.contains i = false) (hd : ∀ d ∈ o.deps, st.mainSet.contains d = true) :
    ∃ st', st.land i = some st' := by
  unfold FState.land
  have hd' : o.deps.all st.mainSet.contains = true := List.all_eq_true.2 hd
  simp only [hc, hm, hd', bind, Option.bind, Bool.not_true, Bool.false_eq_true, ite_false]
  exact ⟨_, rfl⟩

theorem applyOwn_ol (st : FState) (Y : FObjs) (L : List (Record Cli.Hash)) (i : ChangeId) (p : Path)
    (X : FRC) : ({ st with objs := Y, log := L } : FState).applyOwn i p X = st.applyOwn i p X := by
  cases p <;> rfl

theorem mergeSnaps_ol (st : FState) (Y : FObjs) (L : List (Record Cli.Hash)) (p : Path) :
    ∀ ds, ({ st with objs := Y, log := L } : FState).mergeSnaps p ds = st.mergeSnaps p ds
  | [] => rfl
  | [_] => rfl
  | d :: d' :: ds => by
    show FRC.join _ p _ (({ st with objs := Y, log := L } : FState).mergeSnaps p (d' :: ds)) = _
    rw [mergeSnaps_ol st Y L p (d' :: ds)]; rfl

theorem landMap_ol (st : FState) (Y : FObjs) (L : List (Record Cli.Hash)) (i : ChangeId)
    (deps : List ChangeId) : ({ st with objs := Y, log := L } : FState).landMap i deps = st.landMap i deps := by
  have hw : ({ st with objs := Y, log := L } : FState).writesOf i = st.writesOf i := rfl
  cases deps with
  | nil =>
    simp only [landMap, hw, applyOwn_ol, mergeSnaps_ol]
  | cons d ds =>
    cases ds with
    | nil => simp only [landMap, hw, applyOwn_ol]; rfl
    | cons d' ds => simp only [landMap, hw, applyOwn_ol, mergeSnaps_ol]

theorem landHead_ol (st : FState) (Y : FObjs) (L : List (Record Cli.Hash)) (i : ChangeId)
    (deps : List ChangeId) (m : PMapF) :
    ({ st with objs := Y, log := L } : FState).landHead i deps m = st.landHead i deps m := by
  have hh : ({ st with objs := Y, log := L } : FState).headApply i = st.headApply i := by
    simp only [headApply, applyOwn_ol]; rfl
  unfold landHead
  simp only [hh]

theorem land_ol (st : FState) (i : ChangeId) (Y : FObjs) (L : List (Record Cli.Hash)) :
    ({ st with objs := Y, log := L } : FState).land i = (st.land i).map ({ · with objs := Y, log := L }) := by
  unfold FState.land
  simp only [landMap_ol, landHead_ol]
  cases st.changes[i]? with
  | none => rfl
  | some o =>
    simp only [bind, Option.bind]
    cases st.mainSet.contains i <;> cases o.deps.all st.mainSet.contains <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false, Option.map_some,
        Option.map_none] <;> rfl

end FState

end Mochi.Impl.Fast
