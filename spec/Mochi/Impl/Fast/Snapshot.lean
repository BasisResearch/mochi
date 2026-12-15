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

end Mochi.Impl.Fast
