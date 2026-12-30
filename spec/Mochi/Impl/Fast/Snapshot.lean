import Mochi.Impl.Fast.Store
import Mochi.Impl.Fast.TreeFast

/-!
# Fast checkout and snapshot

`checkout` and `snapshot` of `WorkspaceDefs.lean`, step for step, with the
line parts on `FL` (`FL.flatten`, `diffLinesF`) and the change produced
compactly (`CObj`). The tree parts are the reference functions themselves.
To be proved: `snapshotF` expands to `snapshot` on the abstracted view, and
`checkoutF` is `checkout` of it (`Fast/SnapshotProof.lean`).
-/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

structure FView where
  env : Env
  get : Path → FRC
  texts : Std.HashMap Nat ByteArray

def FView.fileLines (v : FView) (f : Tree.Inode) : Option (List (Nat × Bytes)) := do
  let d ← FL.flatten v.env (v.get (fileKey f)).asLines
  d.mapM fun x => v.texts[x]?.map fun b => (x, b.toList)

def FView.checkout (v : FView) : Option Workspace := do
  let tops := (v.get treePath).treeOps.toList
  let t ← TreeK.flatten ⟨tops⟩
  (liveFiles tops t).mapM fun (f, path) => do
    let ls ← v.fileLines f
    pure (path, joinLines (ls.map (·.2)))

structure BuildF where
  next : Nat
  edits : Array CEdit
  texts : Array (Nat × Bytes)
  inodes : List (List String × Tree.Inode)

def BuildF.treeOp (b : BuildF) (raw : Tree.Raw) : BuildF :=
  { b with next := b.next + 1, edits := b.edits.push (.tree b.next raw) }

def BuildF.lineOps (b : BuildF) (v : FView) (f : Tree.Inode) (old : List (Nat × Bytes))
    (new : List Bytes) : BuildF :=
  let (ops, ts, n) := diffLinesF old new b.next
  { b with next := n
           edits := b.edits ++ ops.map (fun (i, r) => CEdit.line "f" [toString f] i r)
           texts := b.texts ++ ts }

def BuildF.make (b : BuildF) (v : FView) (W : Workspace) (path : List String) : BuildF :=
  let parent : Tree.Parent := match b.inodes.lookup path.dropLast with
    | some d => .inode d
    | none => .root
  let isFile := (W.lookup path).isSome
  let f := b.next
  let b := b.treeOp (.mk parent (path.getLast?.getD "") (if isFile then .file else .dir))
  let b := { b with inodes := b.inodes ++ [(path, f)] }
  match W.lookup path with
  | some bytes => b.lineOps v f [] (splitLines bytes)
  | none => b

def FView.snapshot (v : FView) (W : Workspace) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String)) : CObj :=
  let tops := (v.get treePath).treeOps.toList
  let wanted : List (List String × Bool) := (wantedDirs W).map (·, false) ++ W.map fun (p, _) => (p, true)
  let live : List (Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t => t.filterMap fun (f, _) => (pathOf t (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK (Tree.kindOf tops f) = true
        (f, path, isFile, if isFile then v.fileLines f else none)
  let keep (e : Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) : Bool :=
    wanted.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || e.2.2.2.isSome) &&
      live.all fun e' => !(e'.2.1.isPrefixOf e.2.1 && e'.2.1 != e.2.1) || !e'.2.2.1
  let kept := live.filter keep
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : BuildF := ⟨next, #[], #[], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let toMake := (wanted.map (·.1)).filter (fun p => !(kept.any (·.2.1 == p)))
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  let b3 := kept.foldl (fun b e => match e.2.2.2, W.lookup e.2.1 with
    | some old, some bytes => b.lineOps v e.1 old (splitLines bytes)
    | _, _ => b) b2
  ⟨cid, deps, readKeys tops rd, info, b3.edits.toList, b3.texts.toList.map BA.entA⟩



/-- **The change a landing that also sets modes produces** (C31-R-modes-fold): the content
object with that landing's OWN mode ops appended as tree edits, taking ids above every id
the content edits took.

Built BESIDE `FView.snapshot` rather than by widening it. A constant's arity is part of
the elaborated statement of every theorem that mentions it, so widening the builder moved
94 pinned statements and one approved name (change 2186, reverted by 2187); this adds a
definition and moves none. Raw `.tree` edits are the shape a chmod change already has --
`FState.doChmods` emits exactly that -- so the ops are the companion's own ops, written
into this change instead of a second one.

SUPERSEDED, AND UNUSED: the seed below is `0`, so with NO content edits this hands the mode
ops ids 0, 1, ... instead of ids above the store's `nextId`, and `FState.submit` checks only
the CHANGE id -- such a change is accepted silently with colliding op ids. A landing that
only sets a mode is exactly that case. Do NOT point a call site back here: fold at the
builder level with `FView.snapshotM`, or, where the object came from a memo and there is no
builder left, use `CObj.withModeEditsAt` with the store's `nextId`. Kept only because
deleting it moves `withModeEdits_nil`, a pinned theorem; it goes with the companion-path
deletions. -/
def CObj.withModeEdits (o : CObj) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : CObj :=
  let next := o.edits.foldl (fun n e => max n (e.id + 1)) 0
  { o with edits := o.edits ++ ms.zipIdx.map fun ((f, p, n, k), j) =>
      .tree (next + j) (.chmod f p n k) }

/-- With no mode ops it is the content object itself, so the folded path and the existing
one cannot differ where there is nothing to fold. -/
@[simp] theorem CObj.withModeEdits_nil (o : CObj) : o.withModeEdits [] = o := by
  unfold CObj.withModeEdits
  simp

#print axioms CObj.withModeEdits_nil

/-- One mode op as a tree op on the FAST builder, mirroring `Build.chmodOp` exactly so that
the proved `BRel.treeOp` carries a whole fold of them across the simulation
(C31-R-modes-fold). -/
def BuildF.chmodOp (b : BuildF) (x : Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind) : BuildF :=
  b.treeOp (.chmod x.1 x.2.1 x.2.2.1 x.2.2.2)

/-- Folding mode ops onto the fast builder appends exactly the edits `withModeEdits` appends,
at ids counted from `next`. The offset is carried as a hypothesis, as in `expand_chmods`. -/
theorem BuildF.chmodOp_fold_edits (nid : Nat) :
    ∀ (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) (b : BuildF) (j0 : Nat),
      b.next = nid + j0 →
      (ms.foldl BuildF.chmodOp b).edits.toList = b.edits.toList ++
        ((ms.zipIdx j0).map fun x => CEdit.tree (nid + x.2)
          (.chmod x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2))
  | [], b, j0, _ => by simp
  | x :: r, b, j0, hb => by
    simp only [List.foldl_cons, List.zipIdx_cons, List.map_cons]
    rw [BuildF.chmodOp_fold_edits nid r (BuildF.chmodOp b x) (j0 + 1) (by
      simp [BuildF.chmodOp, BuildF.treeOp, hb, Nat.add_assoc])]
    simp only [BuildF.chmodOp, BuildF.treeOp, Array.toList_push, hb, List.append_assoc,
      List.cons_append, List.nil_append]

/-- **The change a landing that also sets modes produces**, folded into the SAME builder the
content went through (C31-R-modes-fold), so the mode ops draw their ids from `next` -- the
store's `nextId` -- exactly as the reference `Impl.snapshotM` does.

Replaces `CObj.withModeEdits` at the folding sites. That one seeds its counter at ZERO
(`o.edits.foldl (max · (e.id+1)) 0`), so a landing with NO content edits -- a `chmod +x` on an
otherwise untouched file, the main case the file-modes fix exists for -- handed the mode ops
ids 0, 1, ... instead of ids above `nextId`, and `FState.submit` validates only the CHANGE id,
so such a change was accepted silently. Folding at the builder level cannot have that bug:
there is one counter and the content already advanced it. -/
def FView.snapshotM (v : FView) (W : Workspace) (cid : ChangeId) (deps : List ChangeId) (info : Meta)
    (next : Nat) (rd : List (List String))
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : CObj :=
  let tops := (v.get treePath).treeOps.toList
  let wanted : List (List String × Bool) := (wantedDirs W).map (·, false) ++ W.map fun (p, _) => (p, true)
  let live : List (Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) :=
    match TreeK.flatten ⟨tops⟩ with
    | none => []
    | some t => t.filterMap fun (f, _) => (pathOf t (t.length + 1) (.inode f)).map fun path =>
        let isFile := Tree.isFileK (Tree.kindOf tops f) = true
        (f, path, isFile, if isFile then v.fileLines f else none)
  let keep (e : Tree.Inode × List String × Bool × Option (List (Nat × Bytes))) : Bool :=
    wanted.contains (e.2.1, e.2.2.1) && (!e.2.2.1 || e.2.2.2.isSome) &&
      live.all fun e' => !(e'.2.1.isPrefixOf e.2.1 && e'.2.1 != e.2.1) || !e'.2.2.1
  let kept := live.filter keep
  let gone : List Tree.Inode := match TreeK.flatten ⟨tops⟩ with
    | none => (Tree.support tops).filter fun f => (aliveTargets' tops f).any Option.isSome
    | some _ => (live.filter (!keep ·)).map (·.1)
  let b0 : BuildF := ⟨next, #[], #[], kept.map fun e => (e.2.1, e.1)⟩
  let b1 := gone.foldl (fun b f => b.treeOp (.rm f)) b0
  let toMake := (wanted.map (·.1)).filter (fun p => !(kept.any (·.2.1 == p)))
  let toMake := toMake.mergeSort fun p q => p.length ≤ q.length
  let b2 := toMake.foldl (fun b p => b.make v W p) b1
  let b3 := kept.foldl (fun b e => match e.2.2.2, W.lookup e.2.1 with
    | some old, some bytes => b.lineOps v e.1 old (splitLines bytes)
    | _, _ => b) b2
  -- the landing's OWN mode ops, folded into the SAME builder so their ids come from `next`
  let b4 := ms.foldl BuildF.chmodOp b3
  ⟨cid, deps, readKeys tops rd, info, b4.edits.toList, b4.texts.toList.map BA.entA⟩

/-- With nothing to fold it IS the content snapshot, so a landing with no mode ops takes
exactly the route it took before. -/
@[simp] theorem FView.snapshotM_nil (v : FView) (W : Workspace) (cid : ChangeId)
    (deps : List ChangeId) (info : Meta) (next : Nat) (rd : List (List String)) :
    v.snapshotM W cid deps info next rd [] = v.snapshot W cid deps info next rd := by
  unfold FView.snapshotM FView.snapshot
  simp

#print axioms FView.snapshotM_nil

/-- `withModeEdits` with the store's `nextId` as a FLOOR on the ids (C31-R-modes-fold).

Where the object comes out of a memo or a table there is no builder left to fold into, so the
mode ops have to be appended to a finished object; this is that, done correctly. The content
edits took ids `next, next+1, ...` from the one counter, so `max id + 1` is `next + k` whenever
there is at least one of them and the floor changes nothing; with NO content edits the old
`max`-over-nothing was 0, which handed the mode ops ids already in the store. Flooring at
`next` is right in both cases. -/
def CObj.withModeEditsAt (o : CObj) (next : Nat)
    (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : CObj :=
  let n := max (o.edits.foldl (fun n e => max n (e.id + 1)) 0) next
  { o with edits := o.edits ++ ms.zipIdx.map fun ((f, p, nm, k), j) =>
      .tree (n + j) (.chmod f p nm k) }

/-- With nothing to fold it is the object itself. -/
@[simp] theorem CObj.withModeEditsAt_nil (o : CObj) (next : Nat) :
    o.withModeEditsAt next [] = o := by
  unfold CObj.withModeEditsAt
  simp

#print axioms CObj.withModeEditsAt_nil

end Mochi.Impl.Fast
