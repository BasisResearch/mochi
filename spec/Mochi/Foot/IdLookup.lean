import Mochi.Foot.ReplyScan

/-! An ordered logical-store lookup keeps only the first object key for each
change ID. Duplicate or mismatched IDs retain the original scan order. -/
namespace Mochi.Foot.IdLookup
open Mochi Mochi.Impl Mochi.Impl.Fast

def index (R : Rd) (keys : List Nat) : Std.HashMap Nat Nat :=
  keys.foldr (fun key m => match R.obj key with
    | none => m
    | some o => m.insert o.id key) {}

def read (R : Rd) (m : Std.HashMap Nat Nat) (i : Nat) : Option (Change Mochi.Impl.R) :=
  m[i]?.bind fun key => (R.obj key).map Mochi.Forge.Thin.expandT

theorem index_read_eq (R : Rd) (keys : List Nat) (i : Nat) :
    read R (index R keys) i = keys.findSome? (fun key => (R.obj key).bind fun o =>
      if o.id == i then some (Mochi.Forge.Thin.expandT o) else none) := by
  induction keys with
  | nil => simp [read,index]
  | cons key keys ih =>
    cases ho : R.obj key with
    | none => simpa [index,ho,List.findSome?_cons] using ih
    | some o =>
      by_cases hi : i = o.id
      · subst i
        simp [read,index,ho,Std.HashMap.getElem?_insert,List.findSome?_cons]
      · simpa [read,index,ho,hi,Ne.symm hi,Std.HashMap.getElem?_insert,List.findSome?_cons] using ih

@[noinline] def make (R : Rd) : Thunk (Std.HashMap Nat Nat) :=
  Thunk.mk fun _ => index R R.storeOrder.toList

def lookup (R : Rd) (memo : Thunk (Std.HashMap Nat Nat)) (i : Nat) : Option (Change Mochi.Impl.R) :=
  read R memo.get i

theorem lookup_eq (R : Rd) (i : Nat) :
    lookup R (make R) i = ReplyRd.findScan R (·.id == i) := by
  exact index_read_eq R R.storeOrder.toList i

#print axioms index_read_eq
#print axioms lookup_eq
end Mochi.Foot.IdLookup
