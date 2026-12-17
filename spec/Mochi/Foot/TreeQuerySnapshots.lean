import Mochi.Foot.TreeQueryReader

/-! Share compact historical tree roots across one request. Non-tree snapshots
keep the compact key reader's per-file lifetime instead of retaining a table
for every file. The result is the existing observational query reader. -/
namespace Mochi.Foot.TreeQuerySnapshots
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

@[noinline] def reader (cache : KeyCache) (R : Rd) : Rd :=
  let Q := snapshotTreeReader cache R
  let memo := TreeQueryReader.ops Q
  let get := TreeQueryReader.lookup Q memo
  let root := Thunk.mk fun _ => LandTreeMemo.head Q get
  let trees := Thunk.mk fun _ => LandTreeMemo.table cache R get treePath
  let K := snapshotKeysReader cache R
  {R with
    head := fun p => if p = treePath then root.get else R.head p
    snap := fun i p => if R.main.contains i then
      match p with
      | [] => trees.get.getD i (FRC.empty [])
      | _::_ => K.snap i p
    else FRC.empty p}

theorem reader_eq_raw (cache : KeyCache) (R : Rd) :
    reader cache R = TreeQueryReader.reader cache R := by
  unfold reader TreeQueryReader.reader
  dsimp only
  congr 1
  funext i p
  by_cases hi : R.main.contains i = true
  · simp only [hi,ite_true]
    cases p with
    | nil => rfl
    | cons k ks =>
      simp only [snapshotKeysReader,hi,ite_true]
      rfl
  · simp only [hi,Bool.false_eq_true,ite_false]

theorem reader_eq (cache : KeyCache) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) :
    reader cache R = TreeQueryReader.reader cache R := reader_eq_raw cache R

theorem reader_map (cache : KeyCache) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) :
    reader cache R =
      TreeReadMap.reader (TreePastSafe.retain (TreePastIndex.index R)) (TreeQueryReader.known R) := by
  rw [reader_eq cache hl I hR hc,TreeQueryReader.reader_eq cache hl I hR hc]

#print axioms reader_eq_raw
#print axioms reader_eq
#print axioms reader_map
end Mochi.Foot.TreeQuerySnapshots
