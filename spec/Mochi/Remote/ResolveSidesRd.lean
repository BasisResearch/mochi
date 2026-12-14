import Mochi.Remote.ResolveSides
import Mochi.Foot.RefreshConflict
import Mochi.Foot.RefreshResult
import Mochi.Foot.StoreRd

/-! The same recovery policy from mapped per-key reads; no whole-state build. -/
namespace Mochi.Remote.ResolveSidesRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Foot

def conflicts (R : Rd) : List (Nat × List String) :=
  RefreshRd.conflictFilesRead R ++ RefreshRd.conflictFilesLenientRead R

theorem conflicts_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv) :
    conflicts R = ResolveSides.conflicts st := by
  simp only [conflicts, ResolveSides.conflicts, RefreshRd.conflictFilesRead_eq,
    RefreshRd.conflictFilesLenientRead_eq, RefreshRd.conflicts_head hR I,
    RefreshRd.conflicts_lenient_head hR I]

def sideWrites (R : Rd) (dir : String) (fs : List (Nat × List String)) : List Action :=
  (fs.filter fun (f,_) => (fileLinesARd R (R.head (fileKey f))).isNone).flatMap fun (f,p) =>
    (ReplyRd.sidesW R f).flatMap fun (i,b) =>
      [mkParent dir (".mochi" :: "conflicts" :: p),
       safeWrite (underDir dir (".mochi" :: "conflicts" :: p.dropLast ++ [s!"{p.getLast?.getD ""}.{i}"])) b]

theorem sideWrites_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (dir : String) (fs : List (Nat × List String)) :
    sideWrites R dir fs = Agent.sideWrites st st.headView dir fs := by
  have hn (f : Nat) : (fileLinesARd R (R.head (fileKey f))).isNone =
      (st.headView.fileLines f).isNone := by
    rw [hR.head]
    change (fileLinesARd R (st.headView.get (fileKey f))).isNone = _
    rw [fileLinesARd_eq hR st.headView rfl rfl f, fileLines_A]
    simp only [Option.isNone_map]
  have hs (f : Nat) : ReplyRd.sidesW R f = Agent.sides st f := by
    rw [ReplyRd.sidesW_eq hR, ReplyRd.sidesScan_eq, ReplyRd.sides_eq hR I]
  simp only [sideWrites, Agent.sideWrites, hn, hs]

def extras (ws : String) (n : Nat) (files : WorkspaceB) (R : Rd) (j : Bool) : List Action :=
  let fs := conflicts R
  if fs.isEmpty then [] else
    sideWrites R (wsDir ws) fs ++ ResolveSides.ownB (wsDir ws) n (fs.map (·.2)) files ++
    (if j then [] else [say s!"conflict sides saved in {wsDir ws}/.mochi/conflicts/; *.workspace-N is your file before this command. Inspect the sides and edit the working file before resolving.\n"])

theorem extras_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (ws : String) (n : Nat) (files : WorkspaceB) (j : Bool) :
    extras ws n files R j = ResolveSides.extras ws n files st j := by
  simp only [extras, ResolveSides.extras, conflicts_eq hR I, sideWrites_eq hR I]

def add (cmd : ACmd) (base : Bytes) (files : WorkspaceB) (before : Except String StoreRd) (p : Plan) : Plan :=
  match cmd with
  | .land ws _ _ _ j => ResolveSides.landHint ws j p
  | .conflicts j => if j then p else ResolveSides.conflictsHint p
  | .refresh ws j =>
    if ResolveAtomic.failed p then p else
    match before with
    | .ok D => ResolveSides.prependReply p (extras ws (match Base.parse base with | some (.change n) => n | _ => 0) files D.reads j)
    | _ => p
  | _ => p

def addB (req : ReqB) (before : Except String StoreRd) (p : Plan) : Plan :=
  match req with
  | .agent cmd inp => add cmd (bl inp.base) inp.files before p
  | _ => p

/-- Exact full-plan equality, including every recovery byte, under the
existing read agreement and state invariant. No extension is computed here. -/
theorem add_eq (cmd : ACmd) (base : Bytes) (files : WorkspaceB) (D : StoreRd) (st : FState)
    (hD : D.Agrees st) (I : st.Inv) (p : Plan) :
    add cmd base files (.ok D) p =
      ResolveSides.add cmd base files (Thunk.pure (.ok st)) p := by
  cases cmd <;> simp only [add, ResolveSides.add, Thunk.get, Thunk.pure]
  case refresh ws j =>
    split
    · rfl
    · simp only [extras_eq hD.reads I]; rfl

theorem add_batch (cmd : ACmd) (base : Bytes) (files : WorkspaceB)
    (before : Except String StoreRd) (p : Plan) :
    (add cmd base files before p).batch = p.batch := by
  cases cmd <;> simp only [add]
  all_goals repeat' first | split | exact ResolveSides.appendReply_batch _ _ | exact ResolveSides.prependReply_batch _ _ | exact ResolveSides.landHint_batch _ _ _ | exact ResolveSides.conflictsHint_batch _ | rfl

theorem add_server (cmd : ACmd) (base : Bytes) (files : WorkspaceB)
    (before : Except String StoreRd) (p : Plan) :
    (add cmd base files before p).server = p.server := by
  cases cmd <;> simp only [add]
  all_goals repeat' first | split | exact ResolveSides.appendReply_server _ _ | exact ResolveSides.prependReply_server _ _ | exact ResolveSides.landHint_server _ _ _ | exact ResolveSides.conflictsHint_server _ | rfl

#print axioms extras_eq
#print axioms add_eq
#print axioms add_batch
end Mochi.Remote.ResolveSidesRd
