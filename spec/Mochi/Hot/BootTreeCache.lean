import Mochi.Hot.BootShared
import Mochi.Impl.Fast.TreePlacesCache

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK

/-- Substitute the certified tree result; all non-tree keys use the old reader. -/
def lastRowWithTree (st : FState) (X : HotL) (k : Nat) (treeClean : Bool) : List Flag :=
  match st.main[k]? with
  | some cid => match st.changes[cid]? with
    | some o =>
      let t := Forge.Thin.expandT o
      flagList (!(staleHT st X t).isEmpty)
        (!((keys t).filter fun p => !(match p with
          | [] => treeClean
          | _ :: _ => headClean st p)).isEmpty)
    | none => stepFlags (storeOf st) (mainOf st) k
  | none => stepFlags (storeOf st) (mainOf st) k

theorem lastRowWithTree_eq (st : FState) (X : HotL) (k : Nat) (b : Bool)
    (h : b = headClean st []) : lastRowWithTree st X k b = lastRowX st X k := by
  have hf : (fun p => !(match p with | [] => b | _ :: _ => headClean st p)) = (fun p => !headClean st p) := by
    funext p
    cases p <;> simp only [h]
  simp only [lastRowWithTree, lastRowX, hf]
  rfl

def rowNeedsTree (st : FState) (k : Nat) : Bool :=
  match st.main[k]? with
  | some cid => match st.changes[cid]? with
    | some o => (keys (Forge.Thin.expandT o)).contains []
    | none => false
  | none => false

def lastRowCached (st : FState) (X : HotL) (k : Nat) (old : PlaceCache) :
    List Flag × PlaceCache :=
  if rowNeedsTree st k then
    let (tree, next) := flattenCached ⟨(st.head.get treePath).treeOps.toList⟩ old
    (lastRowWithTree st X k tree.isSome, next)
  else (lastRowX st X k, old)

theorem lastRowCached_eq (st : FState) (X : HotL) (k : Nat) (old : PlaceCache) :
    (lastRowCached st X k old).1 = lastRowX st X k := by
  unfold lastRowCached
  split
  · apply lastRowWithTree_eq
    rw [flattenCached_eq]
    rfl
  · rfl

def bootTreeStep (cache : Std.HashMap Cli.Hash ByteArray) (p : Boot)
    (hs : p.1.SnapsHave) (old : PlaceCache) (r : Record Cli.Hash) :
    Except String (Boot × PlaceCache) := do
  let st ← match r with
    | .submit _ => FState.replayHashStep cache p.1 r
    | .land i => do
      let some next := p.1.landShared i hs | throw s!"cannot land change {i}"
      pure { next with log := p.1.log ++ [r] }
  match r with
  | .land i =>
    let a := p.2.1.catchUp st
    let (flags, next) := lastRowCached st a.L (st.main.size - 1) old
    pure ((st, a, p.2.2 ++ (rowOf i flags).toArray), next)
  | .submit _ => pure ((st, p.2.1, p.2.2), old)

theorem bootTreeStep_eq (cache : Std.HashMap Cli.Hash ByteArray) (p : Boot)
    (hs : p.1.SnapsHave) (old : PlaceCache) (r : Record Cli.Hash) :
    (bootTreeStep cache p hs old r).map Prod.fst = bootSharedStep cache p hs r := by
  cases r with
  | submit h =>
    simp only [bootTreeStep, bootSharedStep]
    cases FState.replayHashStep cache p.1 (.submit h) <;> rfl
  | land i =>
    simp only [bootTreeStep, bootSharedStep]
    cases p.1.landShared i hs <;> simp [lastRowCached_eq, Except.map] <;> rfl

def bootTreeFold (cache : Std.HashMap Cli.Hash ByteArray) :
    (rs : List (Record Cli.Hash)) → (p : Boot) → p.1.SnapsHave → PlaceCache → Except String Boot
  | [], p, _, _ => .ok p
  | r :: rs, p, hs, old =>
    match hq : bootTreeStep cache p hs old r with
    | .error e => .error e
    | .ok (q, next) => bootTreeFold cache rs q
        (bootHashStep_snapsHave cache hs r (by
          have h := bootTreeStep_eq cache p hs old r
          rw [hq] at h
          exact (bootSharedStep_eq cache p hs r) ▸ h.symm)) next

theorem bootTreeFold_eq (cache : Std.HashMap Cli.Hash ByteArray)
    (rs : List (Record Cli.Hash)) (p : Boot) (hs : p.1.SnapsHave) (old : PlaceCache) :
    bootTreeFold cache rs p hs old = bootSharedFold cache rs p hs := by
  rw [bootSharedFold_eq]
  induction rs generalizing p old with
  | nil => rfl
  | cons r rs ih =>
    simp only [bootTreeFold, bootHashFold]
    split
    · rename_i e he
      have hf := bootTreeStep_eq cache p hs old r
      rw [he, bootSharedStep_eq] at hf
      have hf : bootHashStep cache p r = .error e := hf.symm
      simp only [hf, bind, Except.bind]
    · rename_i q next hq
      have hf := bootTreeStep_eq cache p hs old r
      rw [hq, bootSharedStep_eq] at hf
      have hf : bootHashStep cache p r = .ok q := hf.symm
      simp only [hf, bind, Except.bind]
      exact ih q _ next

def loadRowsTreeB (ob lb : ByteArray) : Except String (FState × List (ChangeId × List Flag)) := do
  let (objs, oend) := readFramesB ob 0
  unless oend == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs, ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st, _, rows) ← bootTreeFold (objectHashCache os.objs) rs
    ({ (default : FState) with objs := os }, {}, #[]) (FState.snapsHave_default os) {}
  pure (st, rows.toList)

theorem loadRowsTreeB_eq (ob lb : ByteArray) : loadRowsTreeB ob lb = loadRowsSharedB ob lb := by
  simp only [loadRowsTreeB, loadRowsSharedB, bootTreeFold_eq]
  rfl

theorem loadRowsTreeB_eq_loadRows (ob lb : ByteArray) :
    loadRowsTreeB ob lb = loadRows ob.toList lb.toList := by
  rw [loadRowsTreeB_eq, loadRowsSharedB_eq_loadRows]

@[csimp] theorem loadRowsSharedB_eq_tree : @loadRowsSharedB = @loadRowsTreeB := by
  funext ob lb
  exact (loadRowsTreeB_eq ob lb).symm

end Mochi.Impl.Agent
