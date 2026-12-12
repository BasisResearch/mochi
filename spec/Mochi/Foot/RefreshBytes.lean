import Mochi.Foot.RefreshRead

/-! Refresh checkout and synchronization on byte arrays. Conversions to
the original byte lists occur only at changed Action writes. -/
namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def filesAnyB (R : Rd) (get : Path → FRC) : WorkspaceB :=
  let tops := (get treePath).treeOps.toList
  let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
  mkWorkspaceB (fs.map fun (x : Tree.Inode × List String) =>
    match fileLinesARd R (get (fileKey x.1)) with
    | some ls => (x.2, joinBA (ls.map (·.2)))
    | none => (x.2, (((ReplyRd.sidesW R x.1).head?.map (·.2)).getD []).toByteArray))

theorem filesAnyB_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (v : FView) (hv : v.env = st.env) (ht : v.texts = st.texts) :
    (filesAnyB R v.get).toW = Agent.viewFilesAny st v := by
  have hs (f : Nat) : ReplyRd.sidesW R f = Agent.sides st f := by
    rw [ReplyRd.sidesW_eq hR, ReplyRd.sidesScan_eq, ReplyRd.sides_eq hR I]
  unfold filesAnyB Agent.viewFilesAny
  rw [mkWorkspaceB_toW]
  unfold WorkspaceB.toW
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  dsimp only [Function.comp_def]
  rw [fileLinesARd_eq hR v hv ht, fileLines_A]
  cases v.fileLinesA x.1 with
  | none => simp only [Option.map_none, hs, BA.toList_toByteArray]
  | some ls =>
    simp only [Option.map_some, joinBA_toList, List.map_map]
    rfl

def viewFilesAnyB (R : Rd) (base : Option ChangeId) : WorkspaceB :=
  filesAnyB R (baseGetRd R base)

theorem viewFilesAnyB_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (base : Option ChangeId) : (viewFilesAnyB R base).toW = Agent.viewFilesAny st
      (match base with | none => st.headView | some i => st.changeView i) := by
  rw [viewFilesAnyB, baseGetRd_eq hR I]
  cases base <;> exact filesAnyB_eq hR I _ rfl rfl

def syncActsB (dir : String) (have_ W : WorkspaceB) : List Action :=
  (W.flatMap fun (p, b) =>
    if (have_.lookup p).any (fun a => eqB a b) then []
    else [mkParent dir p, safeWrite (underDir dir p) b.toList]) ++
  (have_.filterMap fun (p, _) => if (W.lookup p).isSome then none else some (.rmtree (underDir dir p)))

theorem syncActsB_eq (dir : String) (have_ W : WorkspaceB) :
    syncActsB dir have_ W = syncActs dir have_.toW W.toW := by
  have hb (p : List String) (b : ByteArray) :
      (have_.toW.lookup p == some b.toList) = (have_.lookup p).any (fun a => eqB a b) := by
    rw [lookup_toW]
    cases have_.lookup p with
    | none => rfl
    | some a =>
      apply Bool.eq_iff_iff.2
      simp only [Option.map_some, Option.any_some, beq_iff_eq, Option.some.injEq, eqB_iff]
  have hi (p : List String) : (W.toW.lookup p).isSome = (W.lookup p).isSome := by
    rw [lookup_toW]
    cases W.lookup p <;> rfl
  unfold syncActsB syncActs WorkspaceB.toW
  dsimp only [WorkspaceB.toW] at hb hi
  simp only [List.flatMap_map, List.filterMap_map, Function.comp_def, hb, hi]

end Mochi.Foot.RefreshRd
