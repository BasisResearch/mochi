import Mochi.Foot.TreeQueryReader
import Mochi.Foot.TreePastGroups

/-! The existing query reader with predecessor groups constructed once.
Every reader field is equal even before the store invariant is supplied. -/
namespace Mochi.Foot.TreeQueryFast
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

def tops (Q : Rd) (index : Std.HashMap Nat Tree.Inode)
    (ids : Std.HashMap Nat (List Nat)) (i : Nat) : Array Tree.Op :=
  match Q.obj i with
  | some o =>
    match atKey o.edits [] with
    | [] => #[]
    | e::es =>
      (TreePastGroups.expand index
        (sortIds (((Q.anc i).getD {}).toList.flatMap (cachedTreeIds Q ids)))
        (e::es)).toArray
  | none => #[]

theorem tops_eq (Q index ids i) : tops Q index ids i = TreeQueryReader.tops Q index ids i := by
  simp only [tops,TreeQueryReader.tops,TreePastGroups.expand_eq]
  rfl

@[noinline] def ops (Q : Rd) : Thunk (Std.HashMap Nat (Thunk (Array Tree.Op))) := Thunk.mk fun _ =>
  let index := TreePastIndex.index Q
  let ids := treeIdsCache Q
  KeyEnv.buildMap (fun i => some (Thunk.mk fun _ => tops Q index ids i)) Q.main.toList

theorem ops_eq (Q : Rd) : ops Q = TreeQueryReader.ops Q := by
  simp only [ops,TreeQueryReader.ops,tops_eq]

def lookup (Q : Rd) (memo : Thunk (Std.HashMap Nat (Thunk (Array Tree.Op)))) (i : Nat) : Array Tree.Op :=
  match memo.get[i]? with
  | some t => t.get
  | none => tops Q (TreePastIndex.index Q) (treeIdsCache Q) i

theorem lookup_eq (Q memo i) : lookup Q memo i = TreeQueryReader.lookup Q memo i := by
  simp only [lookup,TreeQueryReader.lookup,tops_eq]
  rfl

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := snapshotTreeReader cache R
  let memo := ops Q
  let get := lookup Q memo
  let root := Thunk.mk fun _ => LandTreeMemo.head Q get
  {R with
    head := fun p => if p = treePath then root.get else R.head p
    snap := fun i p => if R.main.contains i then
      (LandTreeMemo.table cache R get p).getD i (FRC.empty p) else FRC.empty p}

theorem reader_eq (cache : KeyCache) (R : Rd) : reader cache R = TreeQueryReader.reader cache R := by
  simp only [reader,TreeQueryReader.reader,ops_eq,funext (lookup_eq _ _)]

#print axioms tops_eq
#print axioms ops_eq
#print axioms lookup_eq
#print axioms reader_eq
end Mochi.Foot.TreeQueryFast
