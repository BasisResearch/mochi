import Mochi.Foot.ResolveSnapshots

/-! Request-local tree roots. An exact equality check shares existing operation
records, including their large past lists; ids alone never authorize reuse. -/
namespace Mochi.Foot.ResolveRoots
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def shareOp (pool : Std.HashMap Nat Tree.Op) (op : Tree.Op) : Tree.Op :=
  match pool[op.id]? with
  | none => op
  | some old => if old = op then old else op

theorem shareOp_eq (pool) (op : Tree.Op) : shareOp pool op = op := by
  unfold shareOp
  cases pool[op.id]? with
  | none => rfl
  | some old => split <;> simp_all

def shareRoot (pool : Std.HashMap Nat Tree.Op) : FRC → FRC
  | .lines s => .lines s
  | .tree ops has => .tree (ops.map (shareOp pool)) has

theorem shareRoot_eq (pool) (root : FRC) : shareRoot pool root = root := by
  have he : shareOp pool = id := funext (shareOp_eq pool)
  cases root <;> simp [shareRoot,he]

@[noinline] def memoRoot (pool : Std.HashMap Nat Tree.Op) (R : Rd) : Rd :=
  let root := Thunk.mk fun _ => shareRoot pool (R.head treePath)
  {R with head := fun p => if p = treePath then root.get else R.head p}

theorem memoRoot_eq (pool) (R : Rd) : memoRoot pool R = R := by
  have he : (fun p => if p = treePath then
      (Thunk.mk fun _ => shareRoot pool (R.head treePath)).get else R.head p) = R.head := by
    funext p
    by_cases hp : p = treePath <;> simp [hp,shareRoot_eq,Thunk.get]
  change {R with head := (fun p => if p = treePath then
    (Thunk.mk fun _ => shareRoot pool (R.head treePath)).get else R.head p)} = R
  rw [he]

def rootPool (R : Rd) : Std.HashMap Nat Tree.Op :=
  (R.head treePath).treeOps.foldl (fun m op => m.insert op.id op) {}

@[noinline] def memoSnapshotRoot (pool : Std.HashMap Nat Tree.Op) (R : Rd) (c : ChangeId) : Rd :=
  let Q := memoHeads (memoRoot pool {R with head := R.snap c})
  {R with snap := fun i => if i == c then Q.head else R.snap i}

theorem memoSnapshotRoot_eq (pool) (R : Rd) (c : ChangeId) : memoSnapshotRoot pool R c = R := by
  unfold memoSnapshotRoot
  rw [memoRoot_eq,memoHeads_eq]
  have he : (fun i => if i == c then R.snap c else R.snap i) = R.snap := by
    funext i
    by_cases hi : i = c <;> simp [hi]
  change {R with snap := (fun i => if i == c then R.snap c else R.snap i)} = R
  rw [he]

end Mochi.Foot.ResolveRoots

namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

@[noinline] def resolveSharedRootStore (cache : KeyCache) (inp : InputB) (D : StoreRd) : StoreRd :=
  let R := framedSnapshotReader cache (memoHeads (ResolveRoots.memoRoot {} D.reads))
  let E := {D with reads := tipRead R}
  match Base.parse inp.base.toList with
  | some (.change n) =>
    if E.reads.main.contains n then
      {E with reads := ResolveRoots.memoSnapshotRoot (ResolveRoots.rootPool E.reads) E.reads n}
    else E
  | _ => E

theorem resolveSharedRootStore_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hd : D.Agrees st)
    (cache : KeyCache) (hc : cache.Valid D.reads) (inp : InputB) :
    resolveSharedRootStore cache inp D = D := by
  unfold resolveSharedRootStore
  rw [ResolveRoots.memoRoot_eq,memoHeads_eq,framedSnapshotReader_eq hl I hd.reads cache hc]
  dsimp only
  rw [tipRead_eq I hd.reads]
  simp only [ResolveRoots.memoSnapshotRoot_eq]
  split <;> simp

#print axioms ResolveRoots.shareOp_eq
#print axioms ResolveRoots.shareRoot_eq
#print axioms ResolveRoots.memoRoot_eq
#print axioms ResolveRoots.memoSnapshotRoot_eq
#print axioms resolveSharedRootStore_eq
end Mochi.Remote.RdMachine
