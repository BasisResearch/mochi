import Mochi.Impl.Settle
import Mochi.Impl.Fast.Snapshot
import Mochi.Impl.Fast.SnapshotFast

/-! # The merge's settling edits on the fast store (`Mochi.Impl.Settle`) -/

namespace Mochi.Impl.Fast

open Mochi.Impl.TreeK Mochi.Impl.LinesS

/-- What a fast view shows, given its reads: the mapped reader supplies its own. -/
def shownOf (get : Path → FRC) (lines : Tree.Inode → Option (List (Nat × Bytes))) : Shown :=
  ⟨fun f => (get (fileKey f)).asLines.ops, fun f => (lines f).map (·.map (·.2))⟩

def FView.shown (v : FView) : Shown := shownOf v.get v.fileLines

def BuildF.settleFile (b : BuildF) (x : SettleFile) : BuildF :=
  let b := b.treeOp (.rm x.inode)
  (b.treeOp (.mk x.parent x.name x.kind)).lineOps ⟨{}, FRC.empty, {}⟩ b.next [] x.lines

/-- The tree ops of compact edits, whose author had seen the ops `pre` (newest first). -/
def treeOpsC : List Nat → List CEdit → List Tree.Op
  | _, [] => []
  | pre, .tree i r :: es => ⟨i, r, pre⟩ :: treeOpsC (i :: pre) es
  | pre, .line .. :: es => treeOpsC pre es

def settleBF (tops : List Tree.Op) (next : Nat) (main : Shown) (heads : List Shown)
    (skip : Tree.Inode → Bool := fun _ => false) : BuildF :=
  let b0 : BuildF := ⟨next, #[], #[], []⟩
  let p := settlePlan tops next main heads skip
  if p.same.isEmpty && p.files.isEmpty then b0 else
  let b := p.files.foldl BuildF.settleFile (p.same.foldl (fun b f => b.treeOp (.rm f)) b0)
  if (flatten ⟨tops ++ treeOpsC (sortIds (tops.map (·.id))) b.edits.toList⟩).isSome then b else b0

/-- The change a merge of `deps` lands, from what their join and each of them shows. -/
def mergeOf (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat)
    (tops : List Tree.Op) (main : Shown) (heads : List Shown)
    (skip : Tree.Inode → Bool := fun _ => false) : CObj :=
  let b := settleBF tops next main heads skip
  ⟨cid, deps, [], info, b.edits.toList, b.texts.toList.map BA.entA⟩

theorem mergeOf_skip (cid : ChangeId) (deps : List ChangeId) (info : Meta) (next : Nat)
    (tops : List Tree.Op) (main : Shown) (heads : List Shown) (skip : Tree.Inode → Bool)
    (h : ∀ f, skip f = true → heads.any (fun h => (h.ids f).length == (main.ids f).length) = true) :
    mergeOf cid deps info next tops main heads skip = mergeOf cid deps info next tops main heads := by
  unfold mergeOf settleBF
  simp only [settlePlan_skip tops next main heads skip h]

end Mochi.Impl.Fast
