import Mochi.Foot.LandTable
import Mochi.Foot.RefreshBytes
import Mochi.Remote.PlanTU

/-! The existing untouched-file semantics, read from the mapped store. -/
namespace Mochi.Foot.UntouchedRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem sides_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (f : Nat) :
    ReplyRd.sidesW R f = Agent.sides st f := by
  rw [ReplyRd.sidesW_eq hR, ReplyRd.sidesScan_eq, ReplyRd.sides_eq hR I]

def firstSide (R : Rd) (f : Nat) : Option (ChangeId × List (Nat × Bytes)) :=
  (ReplyRd.sidesW R f).head?.bind fun x =>
    ((fileLinesARd R (baseGetRd R (some x.1) (fileKey f))).map (·.map BA.entL)).map (x.1, ·)

theorem firstSide_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) (f : Nat) :
    firstSide R f = sideFirst st f := by
  unfold firstSide sideFirst
  rw [sides_eq hR I]
  cases hs : (Agent.sides st f).head? with
  | none => rfl
  | some x =>
    dsimp only [Option.bind_some]
    rw [baseGetRd_eq hR I]
    rw [fileLinesARd_eq hR (st.changeView x.1) rfl rfl f, ← fileLines_A]

def leftAlone (R : Rd) (W : WorkspaceB) (on : Option ChangeId) : List (Nat × ChangeId) :=
  match on with
  | none => []
  | some n =>
    let get := baseGetRd R (some n)
    let tops := (get treePath).treeOps.toList
    let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
    let tc := treeConflicts tops
    fs.filterMap fun (f, p) =>
      if (fileLinesARd R (get (fileKey f))).isSome || tc.contains f then none else
      match firstSide R f, W.lookup p with
      | some (i, ls), some bytes => if eqLinesB (ls.map (·.2)) bytes then some (f, i) else none
      | _, _ => none

theorem leftAlone_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (W : WorkspaceB) (on : Option ChangeId) : leftAlone R W on = leftAloneB st W on := by
  unfold leftAlone leftAloneB
  cases on with
  | none => rfl
  | some n =>
    dsimp only
    rw [baseGetRd_eq hR I]
    simp only
    congr 1
    funext x
    rw [fileLinesARd_eq hR (st.changeView n) rfl rfl, firstSide_eq hR I]
    rfl

def leftAloneIf (R : Rd) (W : WorkspaceB) (on : Option ChangeId)
    (us : List (Nat × List String)) : List (Nat × ChangeId) :=
  if us.isEmpty then [] else leftAlone R W on

theorem leftAloneIf_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (W : WorkspaceB) (on : Option ChangeId) {us : List (Nat × List String)}
    (hu : us = undecided st on []) : leftAloneIf R W on us = leftAloneB st W on := by
  rw [leftAloneIf, leftAlone_eq hR I]
  exact Agent.leftAloneIf_eq st W on hu

def patch (R : Rd) (la : List (Nat × ChangeId)) : SidePatch :=
  Std.HashMap.ofList (la.map fun x => (fileKey x.1, baseGetRd R (some x.2) (fileKey x.1)))

theorem patch_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (la : List (Nat × ChangeId)) : patch R la = sidePatch st la := by
  simp only [patch, sidePatch, baseGetRd_eq hR I]

def patchedGet (get : Path → FRC) (P : SidePatch) : Path → FRC :=
  if P.isEmpty then get else fun p => P[p]?.getD (get p)

theorem patchedGet_eq (v : FView) (P : SidePatch) : patchedGet v.get P = (v.patchP P).get := by
  unfold patchedGet FView.patchP
  split <;> rfl

theorem patchP_env (v : FView) (P : SidePatch) : (v.patchP P).env = v.env := by
  unfold FView.patchP
  split <;> rfl

theorem patchP_texts (v : FView) (P : SidePatch) : (v.patchP P).texts = v.texts := by
  unfold FView.patchP
  split <;> rfl

def snapshot (R : Rd) (P : SidePatch) (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) : CObj :=
  snapshotWithRd R (patchedGet (baseGetRd R on) P) W R.nextChange
    (match on with | none => frontierRd R | some i => [i]) ⟨ag, it⟩ R.nextId rd

theorem snapshot_empty (R : Rd) (P : SidePatch) (h : P.isEmpty = true)
    (W on ag it rd) : snapshot R P W on ag it rd = snapshotObjRd R W on ag it rd := by
  simp only [snapshot, patchedGet, h, ite_true, snapshotObjRd]
  rfl

theorem snapshot_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (P : SidePatch) (W : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapshot R P W on ag it rd =
      ((match on with | some i => st.changeView i | none => st.headView).patchP P).snapshotB
        W st.nextChange (match on with | none => st.frontier | some i => [i]) ⟨ag, it⟩ st.nextId rd := by
  unfold snapshot
  rw [baseGetRd_eq hR I, hR.nextChange, hR.nextId, frontierRd_eq hR]
  cases on with
  | none =>
    rw [patchedGet_eq]
    exact snapshotWithRd_eq hR _ (patchP_env _ _) (patchP_texts _ _) W _ _ _ _ rd
  | some i =>
    rw [patchedGet_eq]
    exact snapshotWithRd_eq hR _ (patchP_env _ _) (patchP_texts _ _) W _ _ _ _ rd

def snapshotTab (tab : Option TabI) (R : Rd) (P : SidePatch) (W : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) : CObj :=
  if P.isEmpty then Foot.snapshotTab tab R W on ag it rd else snapshot R P W on ag it rd

theorem snapshotTab_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (P W on ag it rd) :
    snapshotTab tab R P W on ag it rd = snapshot R P W on ag it rd := by
  unfold snapshotTab
  split
  · next he => rw [Foot.snapshotTab_eq tab I hR ht, snapshot_empty R P he]
  · rfl

end Mochi.Foot.UntouchedRd
