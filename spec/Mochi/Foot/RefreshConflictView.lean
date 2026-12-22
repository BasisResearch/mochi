import Mochi.Foot.LocalRefreshPair
import Mochi.Foot.ConflictsMeta

/-! Avoid replaying every file graph a second time when a refresh
discovers an undecided inode. A missing entry still uses the graph.
Conflict sides use the same ordering and bytes as the ordinary reader. -/
namespace Mochi.Foot.RefreshConflictView
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open ReplyRd

def writerIds (cache : KeyCache) (R : Rd) (f : Nat) : List ChangeId :=
  (R.writers (fileKey f)).filterMap fun i => (readKeysCache R.obj cache i).map (·.id)

theorem writerIds_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (f : Nat) :
    writerIds cache R f = (writerChanges R (fileKey f)).map (·.id) := by
  unfold writerIds writerChanges
  rw [KeyCache.read_eq cache R hc, List.map_filterMap]
  congr 1
  funext i
  dsimp only
  cases R.obj i <;> rfl

/-- Delayed until a side is needed. Shared by the two views. -/
@[noinline] def readSide (cache : KeyCache) (R : Rd) (edges : Thunk (List (Nat × Nat)))
    (main : Thunk (List Nat)) (f : Nat) : List (ChangeId × Bytes) :=
    let ws := (writerIds cache R f).filter fun i => decide (i ∈ main.get)
    let top := topWritersF edges.get (R.storeOrder.size + 1) ws
    top.filterMap fun i =>
      ((ReplyRd.view R (some i)).lines f).map fun ls => (i,joinLines (ls.map (·.2)))

/-- Return a value so code generation cannot move the thunks into the
per-file function by eta expansion. -/
structure SharedSides where
  get : Nat → List (ChangeId × Bytes)

@[noinline] def sides (cache : KeyCache) (R : Rd) : SharedSides :=
  ⟨readSide cache R (Thunk.mk fun _ => ConflictsMeta.edgesKeys cache R)
    (Thunk.mk fun _ => R.main.toList)⟩

theorem sides_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    (sides cache R).get = sidesW R := by
  funext f
  rw [← sidesCached_eq]
  simp only [sides, readSide, Thunk.get, ConflictsMeta.edgesKeys_eq cache R hc,
    ConflictsMeta.edges_eq, writerIds_eq cache R hc, List.filter_map, sidesCached]
  rfl

def select (t : TabI) (i f : Nat) : Option (List Nat) :=
  if t.c == i then t.m[f]? else none

def lines (t : TabI) (R : Rd) (i f : Nat) : Option (List (Nat × ByteArray)) :=
  match select t i f with
  | some ids => ids.mapM fun x => (R.text x).map fun b => (x,b)
  | none => fileLinesARd R (baseGetRd R (some i) (fileKey f))

theorem lines_eq (t : TabI) (R : Rd) (ht : LocalFlatRead.Exact R t) (i f : Nat) :
    lines t R i f = fileLinesARd R (baseGetRd R (some i) (fileKey f)) := by
  by_cases hi : t.c = i
  · subst i
    simp only [lines,select,beq_self_eq_true,ite_true]
    cases he : t.m[f]? with
    | none => rfl
    | some ids =>
      rw [LocalFlatRead.lines_readFlat,ht f ids he]
      rfl
  · simp [lines,select,hi]

abbrev Entry := Tree.Inode × List String
abbrev Side := Nat → List (ChangeId × Bytes)

def entries (R : Rd) (i : Nat) : List Entry :=
  let tops := (baseGetRd R (some i) treePath).treeOps.toList
  (liveFiles tops (lenientTree tops)).filter fun (_,p) => !p.contains ".mochi"

def row (t : TabI) (R : Rd) (i : Nat) (side : Side) (x : Entry) : List String × ByteArray :=
  match lines t R i x.1 with
  | some ls => (x.2, joinBA (ls.map (·.2)))
  | none => (x.2, (((side x.1).head?.map (·.2)).getD []).toByteArray)

@[noinline] def files (t : TabI) (R : Rd) (i : Nat) (side : Side) : WorkspaceB :=
  mkWorkspaceB ((entries R i).map (row t R i side))

theorem files_eq (t : TabI) (R : Rd) (ht : LocalFlatRead.Exact R t) (i : Nat) :
    files t R i (sidesW R) = RefreshRd.viewFilesAnyB R (some i) := by
  unfold files entries RefreshRd.viewFilesAnyB RefreshRd.filesAnyB
  congr 2
  funext x
  rw [row, lines_eq t R ht]
  cases fileLinesARd R (baseGetRd R (some i) (fileKey x.1)) <;> rfl

/-- Count graph requests at the branch in lines. Side rendering, individual
text lookups and initial table construction are separate work. -/
def measured (t : TabI) (R : Rd) (i : Nat) (side : Side) :
    List Entry → WorkspaceB × Nat
  | [] => ([],0)
  | x::xs =>
    let (ys,n) := measured t R i side xs
    let p := row t R i side x
    (p::ys, if (select t i x.1).isNone then n+1 else n)

theorem measured_eq (t R i side) (xs : List Entry) :
    measured t R i side xs =
      (xs.map (row t R i side), (xs.filter fun x => (select t i x.1).isNone).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [measured,ih,List.map_cons,List.filter_cons]
    split <;> rfl

theorem no_replay (t : TabI) (R : Rd) (i : Nat) (side : Side)
    (h : ∀ x ∈ entries R i, (select t i x.1).isSome) :
    let m := measured t R i side (entries R i)
    (mkWorkspaceB m.1,m.2) = (files t R i side,0) := by
  have hn : (entries R i).filter (fun x => (select t i x.1).isNone) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have hp := h x hx
    cases he : select t i x.1 <;> simp_all
  simp only [measured_eq,hn,List.length_nil,files]

#print axioms sides_eq
#print axioms files_eq
#print axioms measured_eq
#print axioms no_replay
end Mochi.Foot.RefreshConflictView
