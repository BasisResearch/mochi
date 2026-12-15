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

/-- `Agent.keptEdits` on byte arrays: the same filter. The base's bytes are compared as a
list, but only at a path `W` does not have -- `&&` is short-circuit, so a workspace whose
files are all on main converts nothing. -/
def keptEditsB (files : WorkspaceB) (baseAt : List String → Option Bytes) (W : WorkspaceB) :
    WorkspaceB :=
  files.filter fun (p, b) =>
    (W.lookup p).isNone && baseAt p != some b.toList && !p.contains ".mochi"

/-- Converting the workspace commutes with any filter that reads a file only as a list. -/
theorem toW_filter (g : List String → Bytes → Bool) : ∀ files : WorkspaceB,
    WorkspaceB.toW (files.filter fun x => g x.1 x.2.toList)
      = (WorkspaceB.toW files).filter fun x => g x.1 x.2
  | [] => rfl
  | x :: fs => by
    have ih := toW_filter g fs
    simp only [WorkspaceB.toW, List.map_cons, List.filter_cons] at ih ⊢
    cases h : g x.1 x.2.toList
    · simp only [h, Bool.false_eq_true, if_false]
      exact ih
    · simp only [h, if_true]
      exact congrArg _ ih

/-- `Agent.dropView` on byte arrays. -/
def dropViewB (W : WorkspaceB) (files : WorkspaceB) (baseAt : List String → Option Bytes)
    (lost : List (List String)) : WorkspaceB :=
  W.filter fun q =>
    !(lost.contains q.1 && (files.lookup q.1).isSome && baseAt q.1 != (files.lookup q.1).map ByteArray.toList)

theorem dropViewB_eq (W files : WorkspaceB) (baseAt : List String → Option Bytes)
    (lost : List (List String)) :
    (dropViewB W files baseAt lost).toW = Agent.dropView W.toW files.toW baseAt lost := by
  have hi : ∀ p, (files.toW.lookup p).isSome = (files.lookup p).isSome := by
    intro p; rw [lookup_toW]; cases files.lookup p <;> rfl
  have hl : ∀ p, files.toW.lookup p = (files.lookup p).map ByteArray.toList := by
    intro p; rw [lookup_toW]
  unfold dropViewB Agent.dropView
  have hp : (fun (x : List String × Bytes) =>
        !(lost.contains x.1 && (files.toW.lookup x.1).isSome && baseAt x.1 != files.toW.lookup x.1))
      = fun x => !(lost.contains x.1 && (files.lookup x.1).isSome && baseAt x.1 != (files.lookup x.1).map ByteArray.toList) := by
    funext x; rw [hi, hl]
  rw [hp]
  exact toW_filter (fun p _ =>
    !(lost.contains p && (files.lookup p).isSome && baseAt p != (files.lookup p).map ByteArray.toList)) W

theorem keptEditsB_eq (files : WorkspaceB) (baseAt : List String → Option Bytes)
    (W : WorkspaceB) :
    (keptEditsB files baseAt W).toW = Agent.keptEdits files.toW baseAt W.toW := by
  have hi (p : List String) : (W.toW.lookup p).isNone = (W.lookup p).isNone := by
    rw [lookup_toW]; cases W.lookup p <;> rfl
  have hp : (fun (x : List String × Bytes) =>
        (W.toW.lookup x.1).isNone && baseAt x.1 != some x.2 && !x.1.contains ".mochi")
      = fun x => (W.lookup x.1).isNone && baseAt x.1 != some x.2 && !x.1.contains ".mochi" := by
    funext x; rw [hi]
  unfold keptEditsB Agent.keptEdits
  rw [hp]
  exact toW_filter (fun p b => (W.lookup p).isNone && baseAt p != some b && !p.contains ".mochi")
    files

theorem toW_append (A B : WorkspaceB) : (A ++ B).toW = A.toW ++ B.toW := List.map_append ..

/-- What the reply reads off the kept list: its paths. -/
theorem keptEditsB_fst (files : WorkspaceB) (baseAt : List String → Option Bytes)
    (W : WorkspaceB) :
    (keptEditsB files baseAt W).map (·.1)
      = (Agent.keptEdits files.toW baseAt W.toW).map (·.1) := by
  rw [← keptEditsB_eq]
  simp [WorkspaceB.toW, List.map_map, Function.comp_def]

theorem keptEditsB_isEmpty (files : WorkspaceB) (baseAt : List String → Option Bytes)
    (W : WorkspaceB) :
    (keptEditsB files baseAt W).isEmpty = (Agent.keptEdits files.toW baseAt W.toW).isEmpty := by
  rw [← keptEditsB_eq]
  cases keptEditsB files baseAt W <;> rfl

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
