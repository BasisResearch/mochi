import Mochi.Foot.TreeQuerySnapshots

/-! Keep a small recent-root cache after constructing the historical table.
Older roots use the same table fold on demand. The cache policy affects only
retention and reuse; even malformed readers have exactly the old values. -/
namespace Mochi.Foot.TreeQueryRecent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

def select (m : Std.HashMap Nat FRC) (ids : List Nat) : Std.HashMap Nat FRC :=
  KeyEnv.buildMap (fun i => m[i]?) ids

def lookup (make : Unit → Std.HashMap Nat FRC) (memo : Thunk (Std.HashMap Nat FRC))
    (i : Nat) : FRC :=
  match memo.get[i]? with
  | some x => x
  | none => (make ()).getD i (FRC.empty [])

theorem lookup_eq (make : Unit → Std.HashMap Nat FRC) (ids : List Nat) (i : Nat) :
    lookup make (Thunk.mk fun _ => select (make ()) ids) i =
      (make ()).getD i (FRC.empty []) := by
  have h := KeyEnv.buildMap_inv (fun j => (make ())[j]?) ids {}
    (fun _ => .inl (by simp)) i
  change (select (make ()) ids)[i]? = none ∨
    (select (make ()) ids)[i]? = (make ())[i]? at h
  change (match (select (make ()) ids)[i]? with
    | some x => x
    | none => (make ()).getD i (FRC.empty [])) = _
  rcases h with h | h
  · rw [h]
  · rw [h,Std.HashMap.getD_eq_getD_getElem?]
    cases (make ())[i]? <;> rfl

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := snapshotTreeReader cache R
  let memo := TreeQueryReader.ops Q
  let get := TreeQueryReader.lookup Q memo
  let root := Thunk.mk fun _ => LandTreeMemo.head Q get
  let make := fun (_ : Unit) => LandTreeMemo.table cache R get treePath
  let recent := Thunk.mk fun _ => select (make ()) (R.main.toList.reverse.take 8)
  let K := snapshotKeysReader cache R
  {R with
    head := fun p => if p = treePath then root.get else R.head p
    snap := fun i p => if R.main.contains i then
      match p with
      | [] => lookup make recent i
      | _::_ => K.snap i p
    else FRC.empty p}

theorem reader_eq (cache : KeyCache) (R : Rd) :
    reader cache R = TreeQuerySnapshots.reader cache R := by
  unfold reader TreeQuerySnapshots.reader
  dsimp only
  congr 1
  funext i p
  by_cases hi : R.main.contains i = true
  · simp only [hi,ite_true]
    cases p with
    | nil => exact lookup_eq _ _ i
    | cons k ks => rfl
  · simp only [hi,Bool.false_eq_true,ite_false]

@[csimp] theorem reader_eq_recent : @TreeQuerySnapshots.reader = @reader := by
  funext cache R
  exact (reader_eq cache R).symm

#print axioms lookup_eq
#print axioms reader_eq
#print axioms reader_eq_recent
end Mochi.Foot.TreeQueryRecent
