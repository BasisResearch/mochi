import Mochi.Foot.CompactHead
import Mochi.Foot.ReportKeys

/-! Reconstruct a key's historical snapshots from compact change metadata and
the current op/ancestor readers. The original mapped callback decodes whole
writer objects to rebuild a per-key operation cache. The compact path retains
the same final-environment replay and preserves the original callback outside
main. It constructs no loaded store. -/

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

@[noinline] def snapshotTreeReader (cache : KeyCache) (R : Rd) : Rd :=
  {R with obj := fun i => (readKeysCache R.obj cache i).map ChangeKeys.treeObj}

theorem snapshotTreeReader_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    snapshotTreeReader cache R = treeObjects R := by
  unfold snapshotTreeReader
  rw [KeyCache.read_eq cache R hc]
  have he : (fun i => ((R.obj i).map changeKeys).map ChangeKeys.treeObj) =
      (fun i => (R.obj i).map treeObj) := by
    funext i
    cases h : R.obj i <;> rfl
  rw [he]
  rfl

@[noinline] def snapshotOwnKeys (cache : KeyCache) (R : Rd) (i : Nat) (p : Path) (X : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree (topsOf (snapshotTreeReader cache R) i) X
  | k::ks => .lines (applyFunctional R.op R.anc
      (keyLineIds (readKeysCache R.obj cache) i (k::ks)) X.asLines)

theorem snapshotOwnKeys_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (i p X) :
    snapshotOwnKeys cache R i p X = ownFunctional R i p X := by
  cases p with
  | nil => rw [snapshotOwnKeys,snapshotTreeReader_eq cache R hc,topsOf_treeObjects]; rfl
  | cons k ks =>
    simp only [snapshotOwnKeys,ownFunctional,KeyCache.read_eq cache R hc,keyLineIds_eq]


def snapshotJoin (R : Rd) (p : Path) (a b : FRC) : FRC :=
  match p with
  | [] => FRC.applyTree b.treeOps a
  | _::_ => .lines (if b.asLines.opsRev.isEmpty then a.asLines else
      applyFunctional R.op R.anc b.asLines.ops a.asLines)

theorem snapshotJoin_eq {R : Rd} {st : FState} (hR : R.Agrees st) (p a b) :
    snapshotJoin R p a b = FRC.join st.env p a b := by
  rw [← joinRead_eq st.env p a b]
  cases p <;> simp only [snapshotJoin,joinRead,funext hR.op,funext hR.anc,
    applyFunctional_eq,applyRead_eq]

def snapshotMerge (R : Rd) (p : Path) (get : Nat → FRC) : List Nat → FRC
  | [] => FRC.empty p
  | [d] => get d
  | d::e::ds => snapshotJoin R p (get d) (snapshotMerge R p get (e::ds))

theorem snapshotMerge_eq {R : Rd} {st : FState} (hR : R.Agrees st) (p : Path)
    (get : Nat → FRC) : ∀ ds, snapshotMerge R p get ds = mergeAt st.env p get ds
  | [] => rfl
  | [_] => rfl
  | _::_::_ => by rw [snapshotMerge,mergeAt,snapshotJoin_eq hR,snapshotMerge_eq hR]


theorem snapshotOwnKeys_state {R : Rd} {st : FState}
    {ob lb : ByteArray} (hl : FState.loadB ob lb = .ok st) (I : st.Inv)
    (hR : R.Agrees st) (cache : KeyCache) (hc : cache.Valid R)
    (i : Nat) (hi : st.changes.contains i = true) (p : Path) (X : FRC) :
    snapshotOwnKeys cache R i p X = st.applyOwn i p X := by
  have hlL := hl
  rw [loadB_eq] at hlL
  have hE := KeyEnv.load_ids hlL
  have h2 := ofRd_agrees I (load_tidsDom hlL) hR
  rw [snapshotOwnKeys_eq cache R hc,ownFunctional_eq hE hR.op hR.anc]
  have he : ownHead R i p X = applyOwnR (Rd2.ofRd R) i p X := by cases p <;> rfl
  rw [he,applyOwnR_eq h2 hE hi]


def snapshotStepKeys (cache : KeyCache) (R : Rd) (p : Path) (writers : Std.HashSet Nat)
    (m : Std.HashMap Nat FRC) (i : Nat) : Std.HashMap Nat FRC :=
  let X := snapshotMerge R p (fun d => m.getD d (FRC.empty p)) (cachedDeps cache R i)
  m.insert i (if writers.contains i then snapshotOwnKeys cache R i p X else X)

@[noinline] def snapshotMapKeys (cache : KeyCache) (R : Rd) (p : Path) : Std.HashMap Nat FRC :=
  let writers := Std.HashSet.ofList (R.writers p)
  R.main.toList.foldl (snapshotStepKeys cache R p writers) {}

set_option maxHeartbeats 1000000 in
theorem snapshotMapKeys_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (p : Path) :
    snapshotMapKeys cache R p = frozenSnaps st p st.main := by
  have hd (i : Nat) : cachedDeps cache R i = ((st.changes[i]?).map (·.deps)).getD [] := by
    rw [cachedDeps_eq cache R hc]
    simp only [readDeps,hR.obj]
  have step (i : Nat) (hi : st.changes.contains i = true) (m : Std.HashMap Nat FRC)
      (H : ∀ j, FState.ShapeOK p (m.getD j (FRC.empty p))) :
      snapshotStepKeys cache R p (Std.HashSet.ofList (R.writers p)) m i = frozenStep st p m i := by
    unfold snapshotStepKeys frozenStep
    rw [hd,snapshotMerge_eq hR]
    dsimp only
    have hm := mergeAt_shape st.env p (fun d => m.getD d (FRC.empty p)) H
      (((st.changes[i]?).map (·.deps)).getD [])
    by_cases hw : (Std.HashSet.ofList (R.writers p)).contains i = true
    · rw [if_pos hw,snapshotOwnKeys_state hl I hR cache hc i hi]
    · have hn : p ∉ st.writesOf i := by
        intro hp
        obtain ⟨o,ho⟩ := FState.get_of_contains hi
        have hmem := writer_of_write I ho hp
        have : (Std.HashSet.ofList (R.writers p)).contains i = true := by
          simpa only [Std.HashSet.contains_ofList,List.contains_iff_mem,hR.writers p] using hmem
        exact hw this
      rw [if_neg hw,applyOwn_no_write st i p _ hm hn]
  have aux : ∀ (xs : List Nat), (∀ i ∈ xs, st.changes.contains i = true) →
      ∀ (m : Std.HashMap Nat FRC), (∀ j, FState.ShapeOK p (m.getD j (FRC.empty p))) →
      xs.foldl (snapshotStepKeys cache R p (Std.HashSet.ofList (R.writers p))) m =
        xs.foldl (frozenStep st p) m := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons i xs ih =>
      intro hmem m H
      rw [List.foldl_cons,List.foldl_cons,step i (hmem i (by simp)) m H]
      exact ih (fun j hj => hmem j (by simp [hj])) _ (frozenStep_shape st p m H i)
  unfold snapshotMapKeys frozenSnaps
  rw [hR.main]
  apply aux _ I.mainReg {}
  intro j
  simp only [Std.HashMap.getD_empty]
  exact FState.shapeOK_empty p

@[noinline] def snapshotKeysReader (cache : KeyCache) (R : Rd) : Rd :=
  {R with snap := fun i p => if R.main.contains i then
      (snapshotMapKeys cache R p).getD i (FRC.empty p) else R.snap i p}

theorem snapshotKeysReader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : snapshotKeysReader cache R = R := by
  have hs : (fun i p => if R.main.contains i then
      (snapshotMapKeys cache R p).getD i (FRC.empty p) else R.snap i p) = R.snap := by
    funext i p
    split
    · next hm =>
      have hm' : i ∈ st.main.toList := by simpa [hR.main] using hm
      rw [snapshotMapKeys_eq hl I hR cache hc,frozen_load hl I p i]
      exact (hR.snap i hm' p).symm
    · rfl
  unfold snapshotKeysReader
  rw [hs]

#print axioms snapshotKeysReader_eq
#print axioms snapshotOwnKeys_state
#print axioms snapshotMapKeys_eq
#print axioms snapshotOwnKeys_eq
#print axioms snapshotMerge_eq
end Mochi.Foot
