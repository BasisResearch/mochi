import Mochi.Hot.SnapshotPostShared

/-! Keep the serialized snapshot in its stored byte array until the reply and
retry checks have finished. No action or stored byte is changed. -/
namespace Mochi.Impl.Agent.SnapshotPayloadDeferred
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open ReplanAlign

structure Packet where
  body : ByteArray
  records : Bytes
  message : String

@[noinline] def Packet.actions (p : Packet) : List Action :=
  [.append objFile (frame p.body.toList), .append logFile p.records, say p.message]

theorem raw_putObj {st : FObjs} {o : CObj} {h : Cli.Hash} {os : FObjs}
    (hp : st.putObj cobjC o = some (h, os)) :
    ((os.get h).getD ByteArray.empty).toList = cobjC.enc o := by
  have he := (ObjStore.get_put objHash (FObjs.putObj_some hp)).2
  rw [FObjs.get_view] at he
  cases hg : os.get h with
  | none => simp [hg] at he
  | some bytes => simpa [hg] using he

def finish (st : FState) (on : Option ChangeId) (o : CObj) :
    Except String (FState × Packet) := do
  let cid := st.nextChange
  let some (h, objs) := st.objs.putObj cobjC o | throw "hash collision"
  let body := (objs.get h).getD ByteArray.empty
  let some s := ({st with objs} : FState).submit o | throw "duplicate change id"
  let recs : List (Record Cli.Hash) := [.submit h] ++ (if on.isNone then [.land cid] else [])
  let s ← if on.isNone then (match s.land cid with
      | some s => pure s
      | none => throw "cannot land")
    else pure s
  pure ({s with log := st.log ++ recs},
    ⟨body, writeRecords Codec.bytes recs,
      s!"change {cid}{if on.isNone then " landed" else " submitted"}\n"⟩)

theorem finish_eq (st : FState) (on : Option ChangeId) (o : CObj) :
    (finish st on o).map (fun (s,p) => (s,p.actions)) = SnapshotMemo.finish st on o := by
  cases hp : st.objs.putObj cobjC o with
  | none => simp [finish, SnapshotMemo.finish, hp, Except.map, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | some pair =>
    obtain ⟨h,os⟩ := pair
    have hb := raw_putObj hp
    cases hs : ({st with objs := os} : FState).submit o with
    | none => simp [finish, SnapshotMemo.finish, hp, hs, Except.map, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | some s =>
      cases on with
      | some i => simp [finish, SnapshotMemo.finish, hp, hs, Packet.actions, hb, Except.map, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | none =>
        cases hl : s.land st.nextChange <;>
          simp [finish, SnapshotMemo.finish, hp, hs, hl, Packet.actions, hb, Except.map, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

def snapshot (m : Memo) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    (Except String (FState × Packet)) × Memo :=
  match SnapshotMemo.viewDeps st on with
  | .error e => (.error e,m)
  | .ok (v,deps) =>
    let r := SnapshotMemo.snapshotG m st tab on v W st.nextChange deps ⟨ag,it⟩ st.nextId rd
    (finish st on r.1,r.2)

theorem snapshot_actions (m : Memo) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    (snapshot m st tab W on ag it rd).1.map (fun (s,p) => (s,p.actions)) =
      (SnapshotMemo.doSnapshotG m st tab W on ag it rd).1 := by
  unfold snapshot SnapshotMemo.doSnapshotG
  cases SnapshotMemo.viewDeps st on with
  | error e => rfl
  | ok pair => exact finish_eq st on _

theorem snapshot_memo (m : Memo) (st : FState) (tab : Option TabI) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    (snapshot m st tab W on ag it rd).2 =
      (SnapshotMemo.doSnapshotG m st tab W on ag it rd).2 := by
  unfold snapshot SnapshotMemo.doSnapshotG
  cases SnapshotMemo.viewDeps st on <;> rfl

abbrev Ready := FState × Packet × List Action

def merge (r : Except String (FState × Packet)) (on : Option ChangeId)
    (cid : ChangeId) : Except String Ready := do
  let (s,p) ← r
  if on.isSome then
    let q := ResolvePost.mergeResult s cid
    pure (q.2,p,q.1)
  else pure (s,p,[])

def render : Except String Ready → List Action × Option FState
  | .error e => ([.err (e ++ "\n")],none)
  | .ok (s,p,tail) => (p.actions ++ tail,some s)

theorem merge_eq (r : Except String (FState × Packet)) (on : Option ChangeId)
    (cid : ChangeId) :
    render (merge r on cid) =
      SnapshotMemo.mergeAfter (r.map (fun (s,p) => (s,p.actions))) on cid := by
  cases r with
  | error e => rfl
  | ok pair =>
    obtain ⟨s,p⟩ := pair
    cases on <;> simp [merge,render,SnapshotMemo.mergeAfter,Except.map,pure,Except.pure,bind,Except.bind]

def landResult (m : Memo) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    (Except String Ready) × Memo :=
  if !wfB (mkWorkspaceB files).paths then
    (.error "the directory is not a valid workspace",m)
  else
    let r := snapshot m st tab (mkWorkspaceB files) on ag it rd
    (merge r.1 on cid,r.2)

theorem landResult_eq (m : Memo) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    (render (landResult m tab st files ag it rd on cid).1,
      (landResult m tab st files ag it rd on cid).2) =
      SnapshotPostShared.landResult m tab st files ag it rd on cid := by
  unfold landResult SnapshotPostShared.landResult
  split
  · rfl
  · dsimp only
    rw [merge_eq,snapshot_actions,snapshot_memo]

theorem first_three (p : Packet) (tail : List Action) :
    snapAppends ((p.actions ++ tail).take 3) = true := by
  simp [Packet.actions,snapAppends,say]

theorem frame_nonempty (b : Bytes) : (frame b).isEmpty = false := by
  cases he : frame b with
  | nil =>
    have hn := congrArg List.length he
    simp only [frame,List.length_append,checksum_length,List.length_nil] at hn
    omega
  | cons a as => rfl

end Mochi.Impl.Agent.SnapshotPayloadDeferred
