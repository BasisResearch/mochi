import Mochi.Foot.ReplyWriters
import Mochi.Foot.LandRead

/-! Refresh view and routing consumers of agreeing reads. These helpers
include lenient checkout and changed-read detection; the complete planner
and its soundness theorem are still being implemented. -/
namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge

def paths (v : ReplyRd.View) : List (List String) :=
  match TreeK.flatten ⟨v.tree⟩ with
  | none => []
  | some t => ((liveFiles v.tree t).filter fun (_, p) => !p.contains ".mochi").map (·.2)

def changedPaths (u v : ReplyRd.View) : List (List String) :=
  ((paths u ++ paths v).eraseDups).filter fun p => ReplyRd.fileAt u p != ReplyRd.fileAt v p

theorem changedReplyCaches_eq (u v : ReplyRd.View) :
    Agent.changedCaches (ReplyRd.replyCache u) (ReplyRd.replyCache v) = changedPaths u v := by
  unfold Agent.changedCaches
  rw [ReplyRd.replyCache_lookup, ReplyRd.replyCache_lookup]
  simp only [changedPaths, paths, ReplyRd.replyCache, Thunk.get]
  cases TreeK.flatten ⟨u.tree⟩ <;> cases TreeK.flatten ⟨v.tree⟩ <;> rfl

theorem changedLazyCaches_eq (u v : Thunk ReplyRd.View) :
    Agent.changedCaches (ReplyRd.lazyCache u) (ReplyRd.lazyCache v) = changedPaths u.get v.get := by
  exact changedReplyCaches_eq u.get v.get


theorem changedPaths_ofView (u v : FView) :
    changedPaths (ReplyRd.ofView u) (ReplyRd.ofView v) = Agent.changedPaths u v := rfl

def moved (R : Rd) (n h : ChangeId) (reads : Bytes) : List (List String) :=
  (parseReads reads).filter fun p =>
    ReplyRd.fileAt (ReplyRd.view R (some n)) p != ReplyRd.fileAt (ReplyRd.view R (some h)) p

/-- Reuse each view's lazy path/content index across the loop. -/
def movedM (R : Rd) (n h : ChangeId) (reads : Bytes) : List (List String) :=
  let nc := ReplyRd.lazyCache (Thunk.mk fun _ => ReplyRd.view R (some n))
  let hc := ReplyRd.lazyCache (Thunk.mk fun _ => ReplyRd.view R (some h))
  (parseReads reads).filter fun p =>
    nc.lookup p != hc.lookup p

@[csimp] theorem moved_eq_M : @moved = @movedM := by
  funext R n h reads
  unfold movedM
  simp only [ReplyRd.lazyCache_lookup, Thunk.get] <;> rfl


theorem moved_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (n h : ChangeId) (reads : Bytes) : moved R n h reads =
    (parseReads reads).filter (fun p => fileAt (st.changeView n) p != fileAt (st.changeView h) p) := by
  simp only [moved, ReplyRd.view_eq hR I, ReplyRd.fileAt_ofView]

def filesAny (sides : Nat → List (ChangeId × Bytes)) (v : ReplyRd.View) : List (List String × Bytes) :=
  let fs := (liveFiles v.tree (lenientTree v.tree)).filter fun (_, p) => !p.contains ".mochi"
  mkWorkspace (fs.map fun (x : Tree.Inode × List String) => match v.lines x.1 with
    | some ls => (x.2, joinLines (ls.map (·.2)))
    | none => (x.2, ((sides x.1).head?.map (·.2)).getD []))

theorem filesAny_ofView (st : FState) (v : FView) :
    filesAny (Agent.sides st) (ReplyRd.ofView v) = viewFilesAny st v := rfl

def viewFilesAny (R : Rd) (base : Option ChangeId) : List (List String × Bytes) :=
  filesAny (ReplyRd.sidesW R) (ReplyRd.view R base)

theorem viewFilesAny_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (base : Option ChangeId) : viewFilesAny R base = Agent.viewFilesAny st
      (match base with | none => st.headView | some i => st.changeView i) := by
  have hs : ReplyRd.sidesW R = Agent.sides st := by
    funext f
    rw [ReplyRd.sidesW_eq hR, ReplyRd.sidesScan_eq, ReplyRd.sides_eq hR I]
  rw [viewFilesAny, hs, ReplyRd.view_eq hR I, filesAny_ofView]
  rfl

def changed (R : Rd) (n h : ChangeId) : List (List String) :=
  changedPaths (ReplyRd.view R (some n)) (ReplyRd.view R (some h))

theorem changed_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (n h : ChangeId) :
    changed R n h = Agent.changedPaths (st.changeView n) (st.changeView h) := by
  rw [changed, ReplyRd.view_eq hR I, ReplyRd.view_eq hR I, changedPaths_ofView]

/-- Route a refresh before its one-head or merge continuation. All guards
read only the workspace input and main metadata. -/
def route (R : Rd) (inp : Input) (json : Bool) (ws : String)
    (single : ChangeId → ChangeId → List Action) (merge : ChangeId → List Action) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !R.main.contains n then failA json s!"change {n} has not landed" else
    match frontierRd R with
    | [h] => single n h
    | _ => merge n

/-- The routing prefix is exactly refreshActsOnRK's, for arbitrary kept
rows, report callback and store bytes. -/
theorem route_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change Mochi.Impl.R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) :
    route R inp json ws
      (fun n h => refreshOnFIK (itemsC rows) rep inp json ws o l st n h)
      (fun n => refreshMergeOnRK rows rep inp json ws o l st n) =
      refreshActsOnRK rows rep inp json ws o l st := by
  have hm : (fun n => R.main.contains n) = st.mainSet.contains := by
    funext n
    apply Bool.eq_iff_iff.2
    rw [hR.main]
    simpa using (I.mainSet n).symm
  unfold route refreshActsOnRK
  simp only [hm, frontierRd_eq hR]
  rfl

end Mochi.Foot.RefreshRd
