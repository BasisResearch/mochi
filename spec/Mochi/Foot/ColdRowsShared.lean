import Mochi.Foot.ColdRows

namespace Mochi.Foot.ColdRowsShared
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

structure Meta where
  id : ChangeId
  deps : List ChangeId
  reads : List Path

def project (o : CObj) : Meta := ⟨o.id,o.deps,o.reads⟩

def cache (R : Rd) : Std.HashMap ChangeId Meta :=
  KeyEnv.buildMap (fun i => (R.obj i).map project) R.storeOrder.toList

def get (R : Rd) (m : Std.HashMap ChangeId Meta) (i : ChangeId) : Option Meta :=
  match m[i]? with
  | some h => some h
  | none => (R.obj i).map project

theorem get_eq (R : Rd) : get R (cache R) = fun i => (R.obj i).map project := by
  funext i
  have h := KeyEnv.buildMap_inv (fun j => (R.obj j).map project) R.storeOrder.toList {}
    (fun _ => .inl (by simp)) i
  change (cache R)[i]? = none ∨ (cache R)[i]? = (R.obj i).map project at h
  unfold get
  rcases h with h | h
  · rw [h]
  · rw [h]
    cases R.obj i <;> rfl

def edges (R : Rd) (m : Std.HashMap ChangeId Meta) : List (ChangeId × ChangeId) :=
  R.storeOrder.toList.flatMap fun i => match get R m i with
    | none => []
    | some o => o.deps.map (o.id, ·)

theorem edges_eq (R : Rd) : edges R (cache R) = ReplyRd.edges R := by
  unfold edges ReplyRd.edges ReplyRd.flatScan
  rw [get_eq]
  congr 1
  funext i
  dsimp only
  cases R.obj i <;> rfl

def stale (adj : Thunk (Std.HashMap Nat (List Nat))) (R : Rd)
    (es : List (Nat × Nat)) (M : List ChangeId) (cid : ChangeId) (reads : List Path) : Bool :=
  match reads with
  | [] => false
  | rs@(_::_) =>
    let main := Std.HashSet.ofList M
    let q := sidePast adj.get (R.storeOrder.size+1) cid
    rs.any fun p => (R.writers p).any fun i =>
      main.contains i && i != cid && !sideHas es q i

theorem stale_eq (R : Rd) (es : List (Nat × Nat)) (M : List ChangeId)
    (cid : ChangeId) (reads : List Path) :
    stale (Thunk.mk fun _ => adjOf es) R es M cid reads = ColdRows.stale R es M cid reads := rfl

@[noinline] def rows (R : Rd) (bad : Array Bool) : List (ChangeId × List Flag) :=
  let m := cache R
  let es := edges R m
  let adj := Thunk.mk fun _ => adjOf es
  let main := R.main.toList
  main.zipIdx.flatMap fun (cid,k) => match get R m cid with
    | none => []
    | some o => rowOf cid (flagList (stale adj R es (main.take k) o.id o.reads) (bad[k]?.getD false))

theorem rows_eq (R : Rd) (bad : Array Bool) : rows R bad = ColdRows.rows R bad := by
  unfold rows ColdRows.rows
  dsimp only
  rw [edges_eq,get_eq]
  congr 1
  funext x
  obtain ⟨cid,k⟩ := x
  dsimp only
  cases R.obj cid <;> rfl

@[csimp] theorem rows_eq_shared : @ColdRows.rows = @rows := by
  funext R bad
  exact (rows_eq R bad).symm

#print axioms get_eq
#print axioms edges_eq
#print axioms stale_eq
#print axioms rows_eq
#print axioms rows_eq_shared
end Mochi.Foot.ColdRowsShared
