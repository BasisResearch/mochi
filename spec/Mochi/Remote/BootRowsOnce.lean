import Mochi.Remote.BootArrays
import Mochi.Hot.BootTreeCache
import Mochi.Hot.BootFlatLinear
import Mochi.Hot.BootFlatClasses
import Mochi.Hot.BootFlatRanks
import Mochi.Hot.BootFlatChains
import Mochi.Hot.BootFlatGrowth
import Mochi.Hot.BootFlatLinks

/-! One replay supplies the old boot snapshot and its certified flag rows. -/
namespace Mochi.Remote
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Crash

abbrev FlagRows := List (ChangeId × List Flag)

structure BootRowSeed where
  snap : SnapT
  rows : FlagRows
  correct : ∃ st, snap.st = .ok st ∧
    loadRows snap.bytes.toList snap.l.toList = .ok (st, rows)

theorem loadRowsTreeB_state (ob lb : ByteArray) :
    (loadRowsTreeB ob lb).map Prod.fst = FState.loadB ob lb := by
  rw [loadRowsTreeB_eq_loadRows, loadRows_fst, loadB_eq]

def bootSnapshotRows (ob lb : ByteArray) : SnapT × Option BootRowSeed :=
  let all := loadRowsTreeB ob lb
  let S : SnapT := ⟨Thunk.pure ob, .empty, lb, all.map Prod.fst⟩
  (S, match h : all with
    | .error _ => none
    | .ok (st, rows) => some ⟨S, rows, by
      refine ⟨st, ?_, ?_⟩
      · simp only [S, h, Except.map]
      · change loadRows (ob ++ ByteArray.empty).toList lb.toList = .ok (st, rows)
        rw [ba_append_empty, ← loadRowsTreeB_eq_loadRows]
        exact h⟩)

theorem bootSnapshotRows_eq (ob lb : ByteArray) :
    (bootSnapshotRows ob lb).1 = SnapT.bootArrays ob lb := by
  change (⟨Thunk.pure ob, .empty, lb, (loadRowsTreeB ob lb).map Prod.fst⟩ : SnapT) =
    ⟨Thunk.pure ob, .empty, lb, FState.loadB ob lb⟩
  rw [loadRowsTreeB_state]

theorem bootSnapshotRows_bytes (co cl : Mochi.Impl.Bytes) :
    (bootSnapshotRows co.toByteArray cl.toByteArray).1 = SnapT.boot co cl := by
  rw [bootSnapshotRows_eq, SnapT.bootArrays_eq]
  simp only [toList_toByteArray]

def fastBootArraysRows (ob lb : ByteArray) : Ret → Option (DStateT × Option BootRowSeed)
  | .enoent =>
    if validB ob && validB lb then
      let (S, rows) := bootSnapshotRows ob lb
      some (.pub S (.wal (.serve ob.size lb.size) (some S) none false), rows)
    else none
  | _ => none

theorem fastBootArraysRows_eq (ob lb : ByteArray) (dirty : Ret) :
    (fastBootArraysRows ob lb dirty).map Prod.fst = fastBootArrays ob lb dirty := by
  cases dirty <;> simp only [fastBootArraysRows, fastBootArrays, Option.map_none]
  split <;> simp only [Option.map_some, Option.map_none, bootSnapshotRows_eq]

def fastBootNextRows : DStateT → Option (DStateT × Option BootRowSeed)
  | .wal (.fastRec co cl) _ _ _ =>
    let (S, rows) := bootSnapshotRows co.toByteArray cl.toByteArray
    some (.pub S (.wal (.serve co.length cl.length) (some S) none false), rows)
  | _ => none

theorem fastBootNextRows_eq (s : DStateT) :
    (fastBootNextRows s).map Prod.fst = fastBootNext s := by
  cases s with
  | wal c S p b =>
    cases c <;> simp only [fastBootNextRows, fastBootNext, Option.map_none]
    simp only [Option.map_some, bootSnapshotRows_bytes]
  | _ => rfl

/-- Recovery's first snapshot shares its replay with its rows. All requests,
commits and other transitions retain the old transition. -/
def dNextRows (mk : Nat → ReqB → SnapT → Plan) : DStateT → DActT × Option BootRowSeed
  | .wal (.recovered co cl) _ _ _ =>
    let (S, rows) := bootSnapshotRows (valid co).toByteArray (valid cl).toByteArray
    (.emit (.recovered (bootFrames co) (bootFrames cl))
      (.pub S (.wal (.serve (bootValid co).size (bootValid cl).size) (some S) none false)), rows)
  | s => (dNextT mk s, none)

theorem dNextRows_eq (mk : Nat → ReqB → SnapT → Plan) (s : DStateT) :
    (dNextRows mk s).1 = dNextT mk s := by
  cases s with
  | wal c S p b =>
    cases c <;> try rfl
    rw [dNextT_eq_bootT]
    simp only [dNextRows, dNextBootT, walBootNext, loadedOf, bootSnapshotRows_bytes]
  | _ => rfl

end Mochi.Remote
