import Mochi.Foot.TreeReadMapPre

namespace Mochi.Foot.TreeReadMap
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

def mapKey (g : Tree.Op → Tree.Op) : Path → FRC → FRC
  | [], x => TreePastCut.frc g x
  | _::_, x => x

theorem get_at (g : Tree.Op → Tree.Op) (read : Path → FRC) (p : Path) :
    get g read p = mapKey g p (read p) := by cases p <;> rfl

theorem join_at (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id)
    (op : LandState.OpRead) (anc : LandState.AncRead) (p : Path) (a b : FRC) :
    LandState.join op anc p (mapKey g p a) (mapKey g p b) = mapKey g p (LandState.join op anc p a b) := by
  cases p with
  | nil => simp only [mapKey,LandState.join,TreePastCut.frc_treeOps,TreePastCut.frc_applyTree g hid]
  | cons k ks => rfl

theorem merge_at (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id)
    (op : LandState.OpRead) (anc : LandState.AncRead) (p : Path) (read : Nat → FRC) (ds : List Nat) :
    LandState.merge op anc p (fun i => mapKey g p (read i)) ds = mapKey g p (LandState.merge op anc p read ds) := by
  induction ds with
  | nil => cases p <;> simp only [LandState.merge,mapKey,TreePastCut.frc_empty]
  | cons i ds ih =>
    cases ds with
    | nil => rfl
    | cons j ds => simp only [LandState.merge,ih,join_at g hid]

theorem own_at (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id) (R : Rd) (o : CObj)
    (ht : (LandState.treeOps R o).map g = LandState.treeOps R o) (p : Path) (x : FRC) :
    LandState.own (reader g R) o p (mapKey g p x) = mapKey g p (LandState.own R o p x) := by
  cases p with
  | nil =>
    have hn : LandState.treeOps (reader g R) o = LandState.treeOps R o := rfl
    simp only [LandState.own,mapKey,hn,TreePastCut.frc_applyTree g hid,ht]
  | cons k ks => rfl

theorem stateSnapshot (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id) (R : Rd) (o : CObj)
    (ht : (LandState.treeOps R o).map g = LandState.treeOps R o) (p : Path) :
    LandState.snapshot (reader g R) o p = mapKey g p (LandState.snapshot R o p) := by
  have ho : LandState.opsAfter (reader g R).op o = LandState.opsAfter R.op o := rfl
  have ha : LandState.ancAfter (reader g R).anc o.id o.deps = LandState.ancAfter R.anc o.id o.deps := rfl
  simp only [LandState.snapshot,ho,ha]
  have hs : (fun d => (reader g R).snap d p) = fun d => mapKey g p (R.snap d p) := by
    funext d
    exact get_at g (R.snap d) p
  rw [hs,merge_at g hid,own_at g hid R o ht]

theorem stateHead (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id) (R : Rd) (o : CObj)
    (ht : (LandState.treeOps R o).map g = LandState.treeOps R o) (p : Path) :
    LandState.head (reader g R) o p = mapKey g p (LandState.head R o p) := by
  have hu : LandState.useSnapshot (reader g R) o = LandState.useSnapshot R o := rfl
  have hw : LandState.writes (reader g R) o = LandState.writes R o := rfl
  simp only [LandState.head,hu]
  split
  · exact stateSnapshot g hid R o ht p
  · simp only [LandState.headApply,hw]
    split
    · rw [show (reader g R).head p = get g R.head p from rfl,get_at]
      exact own_at g hid R o ht p (R.head p)
    · exact get_at g R.head p

theorem afterLand (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id) (R : Rd) (o : CObj)
    (ht : (LandState.treeOps R o).map g = LandState.treeOps R o)
    (has : Cli.Hash → Bool) (log : List (Record Cli.Hash)) :
    LandState.afterLand (reader g R) o has log = reader g (LandState.afterLand R o has log) := by
  have hh : LandState.head (reader g R) o = get g (LandState.head R o) := by
    funext p
    exact (stateHead g hid R o ht p).trans (get_at g _ p).symm
  have hs : (fun i p => if o.id == i then LandState.snapshot (reader g R) o p else (reader g R).snap i p) =
      fun i => get g (fun p => if o.id == i then LandState.snapshot R o p else R.snap i p) := by
    funext i p
    rw [get_at]
    split
    · exact stateSnapshot g hid R o ht p
    · exact get_at g (R.snap i) p
  unfold LandState.afterLand
  rw [hh,hs]
  rfl

theorem result (g : Tree.Op → Tree.Op) (hid : ∀ o, (g o).id = o.id) (R : Rd) (o : CObj)
    (ht : (LandState.treeOps R o).map g = LandState.treeOps R o) :
    PreviewRd.result (reader g R) o = reader g (PreviewRd.result R o) := by
  exact afterLand g hid R o ht _ _

#print axioms result
end Mochi.Foot.TreeReadMap
