import Mochi.Foot.SnapshotKeys

/-! Reuse the current snapshot at its checked immediate parent for paths the
last change did not write. All other snapshots keep compact reconstruction. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

theorem frozenList_shape (st : FState) (p : Path) : ∀ (xs : List Nat)
    (m : Std.HashMap Nat FRC), (∀ j, FState.ShapeOK p (m.getD j (FRC.empty p))) →
    ∀ j, FState.ShapeOK p ((xs.foldl (frozenStep st p) m).getD j (FRC.empty p)) := by
  intro xs
  induction xs with
  | nil => intro m H; exact H
  | cons i xs ih =>
    intro m H
    exact ih _ (frozenStep_shape st p m H i)

theorem snapshot_parent_no_write {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (xs : List Nat) (n h : Nat)
    (hm : st.main.toList = xs ++ [n,h]) (hne : h ≠ n)
    (hd : ((st.changes[h]?).map (·.deps)).getD [] = [n])
    (p : Path) (hw : p ∉ st.writesOf h) : st.snapAt h p = st.snapAt n p := by
  rw [← frozen_load hl I p h,← frozen_load hl I p n]
  unfold frozenSnaps
  rw [hm,List.foldl_append]
  let m := xs.foldl (frozenStep st p) {}
  let m1 := frozenStep st p m n
  have H : ∀ j, FState.ShapeOK p (m.getD j (FRC.empty p)) := by
    apply frozenList_shape st p xs {}
    intro j
    simp only [Std.HashMap.getD_empty]
    exact FState.shapeOK_empty p
  have H1 := frozenStep_shape st p m H n
  change (frozenStep st p m1 h).getD h (FRC.empty p) = (frozenStep st p m1 h).getD n (FRC.empty p)
  unfold frozenStep
  rw [hd]
  simp only [mergeAt]
  simp only [Std.HashMap.getD_insert,beq_self_eq_true,ite_true,
    beq_eq_false_iff_ne.2 hne,Bool.false_eq_true,ite_false]
  exact applyOwn_no_write st h p (m1.getD n (FRC.empty p)) (H1 n) hw


def snapshotWrites (cache : KeyCache) (R : Rd) (h : Nat) : List Path :=
  ((readKeysCache R.obj cache h).map fun m => expandWriteRuns m.writes).getD []

theorem snapshotWrites_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (h : Nat) :
    snapshotWrites cache R h = wrtOf R h := by
  unfold snapshotWrites wrtOf
  rw [KeyCache.read_eq cache R hc]
  cases ho : R.obj h <;> simp [ho,changeKeys,expandWriteRuns_eq]

structure SnapshotFrame where
  parent : Nat
  writes : Std.HashSet Path

def snapshotFrame (cache : KeyCache) (R : Rd) : Option SnapshotFrame :=
  match R.main.toList.reverse with
  | h::n::_ =>
    if h = n then none else
    if R.headIs = some h then
      if cachedDeps cache R h = [n] then
        some ⟨n,Std.HashSet.ofList (snapshotWrites cache R h)⟩
      else none
    else none
  | _ => none

set_option maxHeartbeats 1000000 in
theorem snapshotFrame_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (f : SnapshotFrame)
    (hf : snapshotFrame cache R = some f) (p : Path) (hw : f.writes.contains p = false) :
    R.head p = R.snap f.parent p := by
  unfold snapshotFrame at hf
  cases hr : R.main.toList.reverse with
  | nil => simp only [hr] at hf; cases hf
  | cons h rest =>
    cases rest with
    | nil => simp only [hr] at hf; cases hf
    | cons n xs =>
      simp only [hr] at hf
      split at hf
      · cases hf
      · next hne =>
        split at hf
        · next hhead =>
          split at hf
          · next hdeps =>
            cases hf
            have hm : st.main.toList = xs.reverse ++ [n,h] := by
              have q := congrArg List.reverse hr
              simpa [hR.main,List.reverse_cons,List.append_assoc] using q
            have hd : ((st.changes[h]?).map (·.deps)).getD [] = [n] := by
              simpa only [cachedDeps_eq cache R hc,readDeps,hR.obj] using hdeps
            have hhead' : st.headIs = some h := hR.headIs.symm.trans hhead
            obtain ⟨hhmem,hheadEq⟩ := I.headIs h hhead'
            obtain ⟨o,ho⟩ := FState.get_of_contains (I.mainReg h hhmem)
            have hnot : p ∉ snapshotWrites cache R h := by
              simpa [Std.HashSet.contains_ofList] using hw
            rw [snapshotWrites_eq cache R hc] at hnot
            have hnwrite : p ∉ st.writesOf h := by
              intro hp
              rw [I.mem_writesOf ho p] at hp
              have he : (st.expandChange o).writes = o.edits.map (·.key) := expandEdits_paths o _ [] o.edits
              rw [he] at hp
              exact hnot (by simpa only [wrtOf,hR.obj,ho] using hp)
            have hnmem : n ∈ st.main.toList := by rw [hm]; simp
            exact (hR.head p).trans ((hheadEq p).trans
              ((snapshot_parent_no_write hl I xs.reverse n h hm hne hd p hnwrite).trans
                (hR.snap n hnmem p).symm))
          · cases hf
        · cases hf

@[noinline] def framedSnapshotReader (cache : KeyCache) (R : Rd) : Rd :=
  let base := snapshotKeysReader cache R
  match snapshotFrame cache R with
  | none => base
  | some f =>
    {base with snap := fun i p =>
      if i = f.parent ∧ f.writes.contains p = false then R.head p else base.snap i p}

theorem framedSnapshotReader_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : framedSnapshotReader cache R = R := by
  unfold framedSnapshotReader
  rw [snapshotKeysReader_eq hl I hR cache hc]
  cases hf : snapshotFrame cache R with
  | none => rfl
  | some f =>
    have hs : (fun i p => if i = f.parent ∧ f.writes.contains p = false then R.head p else R.snap i p) = R.snap := by
      funext i p
      split
      · next hp =>
        rcases hp with ⟨rfl,hw⟩
        exact snapshotFrame_sound hl I hR cache hc f hf p hw
      · rfl
    change {R with snap := (fun i p => if i = f.parent ∧ f.writes.contains p = false then R.head p else R.snap i p)} = R
    rw [hs]

#print axioms snapshotFrame_sound
#print axioms framedSnapshotReader_eq
#print axioms snapshot_parent_no_write
end Mochi.Foot
