import Mochi.Foot.After
import Mochi.Impl.Fast.LoadAppend

/-! The runtime reads carry the object-by-hash read needed after a batch.
The original Rd and its contracts remain unchanged. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

structure StoreRd where
  reads : Rd
  objects : Cli.Hash → Option ByteArray

structure StoreRd.Agrees (D : StoreRd) (st : FState) : Prop where
  reads : D.reads.Agrees st
  objects : ∀ h, D.objects h = st.objs.get h

def StoreReadsFor : Except String StoreRd → Except String FState → Prop
  | .ok D, .ok st => D.Agrees st
  | .error e, .error e' => e = e'
  | _, _ => False

/-- Both the per-key reads and the raw object read advance by the same batch. -/
def StoreRd.after (D : StoreRd) (xs ys : List Bytes) : Except String StoreRd := do
  let R ← (Rd2.ofRd D.reads).after ⟨D.objects⟩ xs ys
  let some g := putsF D.objects xs | throw "hash collision in .mochi/objects"
  pure ⟨R.toRd, g⟩

theorem replays_keep_objects : ∀ (rs : List (Record Cli.Hash)) {st st' : FState},
    rs.foldlM FState.replay st = .ok st' → st'.objs = st.objs
  | [], _, _, h => by cases h; rfl
  | r :: rs, st, st', h => by
    simp only [List.foldlM_cons] at h
    cases hr : FState.replay st r with
    | error e => rw [hr] at h; cases h
    | ok s =>
      rw [hr] at h
      exact (replays_keep_objects rs h).trans (replay_objs' hr)

theorem extend_objects {st st' : FState} {xs ys : List Bytes}
    (h : st.extend xs ys = .ok st') :
    ∃ os, xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs = some os ∧ st'.objs = os := by
  unfold FState.extend at h
  cases hp : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs with
  | none => simp only [hp] at h; cases h
  | some os =>
    simp only [hp] at h
    cases hy : ys.mapM (Record.codec Codec.bytes).decode with
    | none => simp only [hy] at h; cases h
    | some rs =>
      simp only [hy] at h
      exact ⟨os, rfl, replays_keep_objects rs h⟩

/-- P8's extension proof now covers the full runtime snapshot data. -/
theorem StoreRd.after_sound {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (xs ys : List Bytes) : StoreReadsFor (D.after xs ys) (st.extend xs ys) := by
  have hR := Mochi.Foot.after_sound ⟨D.objects⟩ (Rd2.ofRd D.reads) st ob lb xs ys hl I
    (ofRd_agrees I (load_tidsDom (by rw [← loadB_eq]; exact hl)) hD.reads) ⟨hD.objects⟩
  dsimp only at hR
  cases hr : (Rd2.ofRd D.reads).after ⟨D.objects⟩ xs ys with
  | error e =>
    cases he : st.extend xs ys with
    | error e' => simpa only [StoreRd.after, hr, bind, Except.bind, StoreReadsFor] using (show e = e' from by simpa only [hr, he, ReadsFor2] using hR)
    | ok s => rw [hr, he] at hR; exact hR.elim
  | ok R =>
    cases he : st.extend xs ys with
    | error e => rw [hr, he] at hR; exact hR.elim
    | ok s =>
      rw [hr, he] at hR
      obtain ⟨os, hp, ho⟩ := extend_objects he
      have hg := putsF_eq xs D.objects st.objs hD.objects
      rw [hp] at hg
      cases hput : putsF D.objects xs with
      | none => rw [hput] at hg; exact hg.elim
      | some g =>
        rw [hput] at hg
        simp only [StoreRd.after, hr, bind, Except.bind, hput, StoreReadsFor, pure, Except.pure]
        exact ⟨hR.toAgrees, fun k => (hg k).trans (by rw [ho])⟩

/-- Reference reads are used only for a boot input other than the mapped prefix. -/
def StoreRd.ofState (st : FState) : StoreRd := ⟨Rd.ofState st, st.objs.get⟩

theorem StoreRd.ofState_agrees (st : FState) : (StoreRd.ofState st).Agrees st :=
  ⟨Mochi.Foot.ofState_agrees st, fun _ => rfl⟩

/-- A concrete boot operation for a pinned mapped prefix. The usual branch
returns its reads; a different input retains the exact reference loader. -/
def StoreRd.bootPinned (objects : Thunk ByteArray) (log : ByteArray) (D : StoreRd)
    (ob lb : ByteArray) : Except String StoreRd :=
  if eqB ob objects.get && eqB lb log then .ok D
  else (FState.loadB ob lb).map StoreRd.ofState

/-- Boot checks and errors are identical for every input, including stores
outside the pinned mapping. The pinned prefix's certificate supplies its reads. -/
theorem StoreRd.bootPinned_sound {objects : Thunk ByteArray} {log : ByteArray}
    {D : StoreRd} {st : FState} (hl : FState.loadB objects.get log = .ok st)
    (hD : D.Agrees st) (ob lb : ByteArray) :
    StoreReadsFor (StoreRd.bootPinned objects log D ob lb) (FState.loadB ob lb) := by
  unfold StoreRd.bootPinned
  split
  · next h =>
    have hh : eqB ob objects.get = true ∧ eqB lb log = true := by simpa only [Bool.and_eq_true] using h
    obtain ⟨ho, hlog⟩ := hh
    have ho' := ByteArray.eq_iff_toList.2 ((eqB_iff _ _).1 ho)
    have hl' := ByteArray.eq_iff_toList.2 ((eqB_iff _ _).1 hlog)
    rw [ho', hl', hl]
    exact hD
  · cases FState.loadB ob lb with
    | error e => exact rfl
    | ok s => exact StoreRd.ofState_agrees s

#print axioms StoreRd.after_sound
#print axioms StoreRd.bootPinned_sound
end Mochi.Foot
