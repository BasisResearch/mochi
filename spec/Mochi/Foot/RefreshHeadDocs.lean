import Mochi.Foot.LocalFlatRead
import Mochi.Foot.HeadDocs
import Mochi.Foot.UFlatRetry

/-! Share the preview's own flat documents between its checkout and conflict
scan. A preview includes the user's edits and need not have a headIs. Its
observational table must describe that exact view, not the historical head. -/
namespace Mochi.Foot.RefreshHeadDocs
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
set_option maxHeartbeats 2000000

/-- Only document queries use this adapter. Actions and side fallbacks retain R. -/
def headReader (R : Rd) : Rd :=
  {R with main := R.main.push 0, headIs := some 0, snap := fun _ => R.head}

@[noinline] def table (R : Rd) : Thunk TabI :=
  Thunk.mk fun _ => buildFlatTab (headReader R) 0

theorem table_c (R : Rd) : (table R).get.c = 0 := rfl

theorem head_get (R : Rd) : baseGetRd (headReader R) (some 0) = R.head := by
  funext p
  simp [baseGetRd,landSnapRd,headReader]

@[noinline] def doc (R : Rd) (t : Thunk TabI) : Nat → Option Lines.Doc :=
  HeadDocs.doc (some t.get) (headReader R)

theorem doc_eq (R : Rd) : doc R (table R) = (ReplyRd.src R []).doc := by
  funext f
  have ht := LocalFlatRead.build_exact (headReader R) 0
  unfold doc HeadDocs.doc
  dsimp only
  rw [table_c]
  simp only [headReader,beq_self_eq_true,ite_true]
  cases hm : (table R).get.m[f]? with
  | none => rfl
  | some ids =>
    have he := ht f ids hm
    change readFlat (headReader R) (baseGetRd (headReader R) (some 0) (fileKey f)).asLines = some ids at he
    rw [head_get,readFlat_eq_ops] at he
    exact he.symm

/-- UFlatRetry's byte-view algorithm with shared documents. Conflicted-side
fallbacks retain the original reader and provenance. -/
def view (R : Rd) (get : Nat → Option Lines.Doc) : WorkspaceB :=
  let tops := (R.head treePath).treeOps.toList
  let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
  mkWorkspaceB (fs.map fun (x : Tree.Inode × List String) =>
    match (get x.1).bind (fun ids => ids.mapM fun i => (R.text i).map fun b => (i,b)) with
    | some ls => (x.2,joinBA (ls.map (·.2)))
    | none => (x.2,(((ReplyRd.sidesW R x.1).head?.map (·.2)).getD []).toByteArray))

theorem view_eq (R : Rd) (get : Nat → Option Lines.Doc)
    (hg : get = (ReplyRd.src R []).doc) :
    view R get = RefreshRd.viewFilesAnyB R none := by
  subst get
  rfl

/-- Reuse the published table-view and head-document equality contracts. The
unconditional preview adapter above supplies their observational counterpart
even when the joined preview has no single historical head. -/
theorem view_tab_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (tab : Option TabI) (ht : TabIFor st tab) :
    view R (HeadDocs.doc tab R) = UFlatRetry.view tab R none := by
  rw [view_eq R _ (HeadDocs.docs_eq hR I tab ht),UFlatRetry.view_eq tab I hR ht]

def conflicts (R : Rd) (get : Nat → Option Lines.Doc) : List Nat :=
  let src := readSource R []
  match Repo.files src with
  | some fs =>
    let live := Std.HashSet.ofList (fs.map (·.1))
    BlameF.rangeFilter (fun f => live.contains f && (get f).isNone) (RefreshRd.nidRead R) []
  | none => BlameF.rangeFilter (fun f => (get f).isNone) (RefreshRd.nidRead R) []

def conflictFiles (R : Rd) (get : Nat → Option Lines.Doc) : List (Nat × List String) :=
  (conflicts R get).filterMap fun f => (Api.pathOf (readSource R []) f).map (f, ·)

def conflictFilesLenient (R : Rd) (get : Nat → Option Lines.Doc) : List (Nat × List String) :=
  let src := readSource R []
  match Repo.files src with
  | some _ => []
  | none =>
    let t := lenientTree src.tree
    (conflicts R get).filterMap fun f => (Mochi.Impl.pathOf t (t.length + 1) (.inode f)).map (f, ·)

theorem conflicts_eq (R : Rd) (get : Nat → Option Lines.Doc)
    (hg : get = (ReplyRd.src R []).doc) : conflicts R get = RefreshRd.conflictsRead R := by
  subst get
  rfl

theorem conflictFiles_eq (R : Rd) (get : Nat → Option Lines.Doc)
    (hg : get = (ReplyRd.src R []).doc) : conflictFiles R get = RefreshRd.conflictFilesRead R := by
  simp only [conflictFiles,RefreshRd.conflictFilesRead,conflicts_eq R get hg]

theorem conflictFilesLenient_eq (R : Rd) (get : Nat → Option Lines.Doc)
    (hg : get = (ReplyRd.src R []).doc) :
    conflictFilesLenient R get = RefreshRd.conflictFilesLenientRead R := by
  simp only [conflictFilesLenient,RefreshRd.conflictFilesLenientRead,conflicts_eq R get hg]
  rfl

#print axioms doc_eq
#print axioms view_eq
#print axioms view_tab_eq
#print axioms conflictFiles_eq
#print axioms conflictFilesLenient_eq
end Mochi.Foot.RefreshHeadDocs
