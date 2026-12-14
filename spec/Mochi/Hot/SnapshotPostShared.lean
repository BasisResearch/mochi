import Mochi.Hot.SnapshotMemo

/-! Keep the post-state already returned by the memoized snapshot. The append
bytes and every failure are the original ones; no serialized object is read
back to recover a state that is still available. -/
namespace Mochi.Impl.Agent.SnapshotPostShared
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open ReplanAlign

theorem extend_submit_land {st s t : FState} {o : CObj} {h : Cli.Hash} {os : FObjs}
    (hp : st.objs.putObj cobjC o = some (h, os))
    (hs : ({st with objs := os} : FState).submit o = some s)
    (cid : ChangeId) (hl : s.land cid = some t) :
    st.extend [cobjC.enc o] (([.submit h, .land cid] : List (Record Cli.Hash)).map
      (Record.codec Codec.bytes).enc) =
      .ok {t with log := st.log ++ [.submit h, .land cid]} := by
  have hp' : FObjs.put (cobjC.enc o) st.objs = some (h, os) := hp
  simp [FState.extend, hp', Codec.decode_encode, pure, Except.pure, bind, Except.bind,
    FState.replay, FObjs.getObj_putObj cobjC hp, hs, FState.land_ol, hl,
    land_objs hl, List.append_assoc]

theorem finish_spec {st s : FState} {on : Option ChangeId} {o : CObj} {as : List Action}
    (hf : SnapshotMemo.finish st on o = .ok (s, as)) :
    snapAppends as = true ∧ afterOn st as = some (.ok s) := by
  unfold SnapshotMemo.finish at hf
  cases hp : st.objs.putObj cobjC o with
  | none => simp [hp] at hf
  | some pair =>
    obtain ⟨h, os⟩ := pair
    cases hs : ({st with objs := os} : FState).submit o with
    | none => simp [hp, hs] at hf
    | some t =>
      cases on with
      | some i =>
        simp only [hp, hs, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          List.append_nil, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        refine ⟨rfl, ?_⟩
        rw [← ResolvePost.frames_one]
        unfold writeRecords
        rw [ResolvePost.after_framed]
        exact congrArg some (ResolvePost.extend_submit hp hs)
      | none =>
        cases hl : t.land st.nextChange with
        | none => simp [hp, hs, hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hf
        | some u =>
          simp only [hp, hs, Option.isNone_none, ↓reduceIte, List.singleton_append,
            hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          refine ⟨rfl, ?_⟩
          rw [← ResolvePost.frames_one]
          unfold writeRecords
          rw [ResolvePost.after_framed]
          exact congrArg some (extend_submit_land hp hs st.nextChange hl)

theorem snapshot_spec {m : Memo} {st s : FState} {tab : Option TabI}
    {W : WorkspaceB} {on : Option ChangeId} {ag it : String} {rd : List (List String)}
    {as : List Action}
    (hf : (SnapshotMemo.doSnapshotG m st tab W on ag it rd).1 = .ok (s, as)) :
    snapAppends as = true ∧ afterOn st as = some (.ok s) := by
  unfold SnapshotMemo.doSnapshotG at hf
  split at hf
  · cases hf
  · exact finish_spec hf

def landResult (m : Memo) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    (List Action × Option FState) × Memo :=
  if !wfB (mkWorkspaceB files).paths then
    (([.err "the directory is not a valid workspace\n"], none), m)
  else
    let r := SnapshotMemo.doSnapshotG m st tab (mkWorkspaceB files) on ag it rd
    (SnapshotMemo.mergeAfter r.1 on cid, r.2)

theorem landResult_acts (m : Memo) (tab : Option TabI) (o l : Thunk Bytes)
    (st : FState) (files : WorkspaceB) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    ((landResult m tab st files ag it rd on cid).1.1,
      (landResult m tab st files ag it rd on cid).2) =
      SnapshotMemo.landStoreG m tab o l st files dir ag it rd on cid := by
  unfold landResult SnapshotMemo.landStoreG SnapshotMemo.snapOnG
  split
  · rfl
  · dsimp only
    cases hr : (SnapshotMemo.doSnapshotG m st tab (mkWorkspaceB files) on ag it rd).1 with
    | error e => simp only [SnapshotMemo.mergeAfter, snapAppends, Bool.not_false, ↓reduceIte]
    | ok r =>
      obtain ⟨s, as⟩ := r
      have h := snapshot_spec hr
      simp only [SnapshotMemo.mergeAfter, h.1, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, h.2, ResolvePost.mergeResult_acts]
      split <;> simp only [List.append_nil]

theorem landResult_after {m : Memo} {tab : Option TabI} {st s : FState}
    {files : WorkspaceB} {ag it : String} {rd : List (List String)} {on : Option ChangeId}
    {cid : ChangeId} {as : List Action}
    (hr : (landResult m tab st files ag it rd on cid).1 = (as, some s)) :
    afterOn st as = some (.ok s) := by
  unfold landResult at hr
  split at hr
  · cases hr
  · cases hs : (SnapshotMemo.doSnapshotG m st tab (mkWorkspaceB files) on ag it rd).1 with
    | error e => simp [hs, SnapshotMemo.mergeAfter] at hr
    | ok r =>
      obtain ⟨t, bs⟩ := r
      have h := (snapshot_spec hs).2
      simp only [hs, SnapshotMemo.mergeAfter] at hr
      split at hr
      · obtain ⟨rfl, he⟩ := Prod.mk.inj hr
        cases Option.some.inj he
        exact ResolvePost.mergeResult_after h cid
      · obtain ⟨rfl, he⟩ := Prod.mk.inj hr
        cases Option.some.inj he
        exact h

#print axioms finish_spec
#print axioms snapshot_spec
#print axioms landResult_acts
#print axioms landResult_after
end Mochi.Impl.Agent.SnapshotPostShared
