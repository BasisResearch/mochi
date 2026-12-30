import Mochi.Impl.WorkspaceDefs

/-!
# A merge settles files whose sides are the same bytes

Two heads that make the same edit insert different line ids, so their merge
used to record a conflict although nobody disagreed (C31-R-identical-sides-conflict).
`settlePlan` finds those files. The merge makes each one again under a new inode
from the agreed bytes, as `mochi resolve` does, rather than keeping one side's
lines: a line op's author must have seen a clean document (`Lines.Hist`), and a
landing that forked off a side and edits its old inode is then reported as
dropped edits instead of vanishing (`tools/models/settle`).

Everything is decided from the tree ops, the op ids and the lines each view
shows, so the reference store, the fast store and the mapped reader share this
one decision.
-/

namespace Mochi.Impl

open Mochi.Impl.TreeK Mochi.Impl.LinesS

/-- What a view shows of its files: the op ids of each, and its lines if they are clean. -/
structure Shown where
  ids : Tree.Inode → List Nat
  lines : Tree.Inode → Option (List Bytes)

/-- A file to make again: where it is, and the lines every side has. -/
structure SettleFile where
  inode : Tree.Inode
  parent : Tree.Parent
  name : Tree.Name
  /-- its mode now, which is not the kind it was first made with (`kindOf`) -/
  kind : Tree.Kind
  lines : List Bytes

structure SettlePlan where
  /-- second copies of a new file: another inode at the same place has the same bytes -/
  same : List Tree.Inode
  files : List SettleFile

/-- The lines all sides of `f` agree on. A head whose ops at `f` another head has all of,
and more, is not a side: it only has an older copy. One side alone settles nothing. -/
def agreed (heads : List Shown) (f : Tree.Inode) : Option (List Bytes) :=
  let cs := heads.map fun h => (h.ids f, h.lines f)
  let sets := cs.map fun c => (c.1.length, Std.HashSet.ofList c.1)
  let sides := cs.filter fun c => sets.all fun d => !(c.1.length < d.1 && c.1.all d.2.contains)
  match sides with
  | c :: d :: ds => c.2.bind fun ls => if (d :: ds).all (·.2 == some ls) then some ls else none
  | _ => none

/-- Placed files that share their place, mode and bytes with one of a lower inode. -/
def sameFiles (tops : List Tree.Op) (lines : Tree.Inode → Option (List Bytes)) : List Tree.Inode :=
  let ps := (Tree.support tops).filterMap fun f =>
    if Tree.isFileK (Tree.kindOf tops f) then (placeOf tops f).bind (·.map (f, ·)) else none
  ps.filterMap fun (f, l) =>
    if ps.any fun (g, m) => g < f && m == l && modeOf tops f != none && modeOf tops g == modeOf tops f &&
        (lines f).isSome && lines g == lines f then some f else none

/-- The tree ops removing `fs`, seen by an author of `tops` who draws ids from `next`. -/
def rmOps (tops : List Tree.Op) (next : Nat) (fs : List Tree.Inode) : List Tree.Op :=
  fs.zipIdx.map fun (f, j) =>
    ⟨next + j, .rm f, ((List.range j).map (next + ·)).reverse ++ sortIds (tops.map (·.id))⟩

/-- What a merge of `heads` settles, where `main` shows their join. `skip` is for a reader that
knows without opening a file that some head has every op of it: it never changes the plan
(`settlePlan_skip`). -/
def settlePlan (tops : List Tree.Op) (next : Nat) (main : Shown) (heads : List Shown)
    (skip : Tree.Inode → Bool := fun _ => false) : SettlePlan :=
  if heads.length < 2 then ⟨[], []⟩ else
  let (same, tree) := match flatten ⟨tops⟩ with
    | some t => ([], some t)
    | none =>
      let fs := sameFiles tops main.lines
      (fs, if fs.isEmpty then none else flatten ⟨tops ++ rmOps tops next fs⟩)
  match tree with
  | none => ⟨[], []⟩
  | some t => ⟨same, t.filterMap fun (f, p, n) =>
      -- A head that has every op of the join is the join: nothing to settle there. This drops
      -- almost every file, so it comes before `modeOf`, which reads the whole tree history.
      if skip f || heads.any (fun h => (h.ids f).length == (main.ids f).length) then none else
      if (main.lines f).isSome then none else
      match modeOf tops f with
      | none => none
      | some k => if !Tree.isFileK (some k) then none else (agreed heads f).map (⟨f, p, n, k, ·⟩)⟩

theorem settlePlan_skip (tops : List Tree.Op) (next : Nat) (main : Shown) (heads : List Shown)
    (skip : Tree.Inode → Bool)
    (h : ∀ f, skip f = true → heads.any (fun h => (h.ids f).length == (main.ids f).length) = true) :
    settlePlan tops next main heads skip = settlePlan tops next main heads := by
  have hs : ∀ f, (skip f || heads.any (fun h => (h.ids f).length == (main.ids f).length)) =
      (false || heads.any (fun h => (h.ids f).length == (main.ids f).length)) := by
    intro f
    cases hk : skip f with
    | false => rfl
    | true => rw [h f hk]; rfl
  unfold settlePlan
  simp only [hs]

/-! ## The merge's edits -/

def View.shown (v : View) : Shown :=
  ⟨fun f => (v.get (fileKey f)).asLines.ops.map (·.id), fun f => (fileLines v f).map (·.map (·.2))⟩

/-- Remove the file and make it again where it was, with the agreed lines. -/
def Build.settleFile (v : View) (b : Build) (x : SettleFile) : Build :=
  let b := b.treeOp (.rm x.inode)
  (b.treeOp (.mk x.parent x.name x.kind)).lineOps v b.next [] x.lines

def treeOpsOf (es : List (Edit repoRegistry)) : List Tree.Op :=
  (⟨0, [], es, [], ⟨"", ""⟩⟩ : Change repoRegistry).opsAt []

/-- The edits of a merge of `heads` on their join `v`: none, unless settling leaves the
tree clean. -/
def settleB (v : View) (heads : List View) (next : Nat) : Build :=
  let tops := (v.get treePath).asTree.ops
  let b0 : Build := ⟨next, sortIds (tops.map (·.id)), [], [], []⟩
  let p := settlePlan tops next v.shown (heads.map View.shown)
  if p.same.isEmpty && p.files.isEmpty then b0 else
  let b := p.files.foldl (Build.settleFile v) (p.same.foldl (fun b f => b.treeOp (.rm f)) b0)
  if (flatten ⟨tops ++ treeOpsOf b.edits⟩).isSome then b else b0

end Mochi.Impl
