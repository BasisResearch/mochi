import Mochi.Foot.FramedSnapshots
import Mochi.Foot.FlatPrefix
import Mochi.Foot.StatusBasisRd

/-! The kept flat-line prefix can move by the canonical TabI step without
reconstructing an unchanged file's line graph. A checked immediate-parent
frame certifies reuse; misses retain the existing functional reader. The
line-pair callback is identified with fileLinesARd under the existing table
invariant, ready for consumers that already pin a reader and valid prefix. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem snapshotFrame_parent_mem (cache : KeyCache) (R : Rd) (f : SnapshotFrame)
    (hf : snapshotFrame cache R = some f) : f.parent ∈ R.main.toList := by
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
      · split at hf
        · split at hf
          · cases hf
            apply List.mem_reverse.1
            rw [hr]
            simp
          · cases hf
        · cases hf

theorem frame_flat_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (fr : SnapshotFrame)
    (hf : snapshotFrame cache R = some fr) (n f : Nat)
    (hn : R.headIs = some n) (hw : fr.writes.contains (fileKey f) = false) :
    flatOf st n f = flatOf st fr.parent f := by
  have hm : fr.parent ∈ st.main.toList := by
    rw [← hR.main]
    exact snapshotFrame_parent_mem cache R fr hf
  have hframe := snapshotFrame_sound hl I hR cache hc fr hf (fileKey f) hw
  have hh := (I.headIs n (hR.headIs.symm.trans hn)).2 (fileKey f)
  have he : st.snapAt n (fileKey f) = st.snapAt fr.parent (fileKey f) :=
    hh.symm.trans ((hR.head _).symm.trans (hframe.trans (hR.snap _ hm _)))
  unfold flatOf
  rw [he]

theorem tabEntry_eq_flat {st : FState} {t : TabI} (ht : t.OK st)
    (n f : Nat) (ids : List Nat) (hm : t.m[f]? = some ids) :
    t.entry st n f ids = flatOf st n f := by
  unfold TabI.entry
  split
  · next h => rw [sameG_eq h,ht f ids hm]
  · rfl

/-- The current head does not need historical snapshot reconstruction. -/
def flatCurrentRd (R : Rd) (n f : Nat) : Option (List Nat) :=
  if R.headIs = some n then readFlat R (R.head (fileKey f)).asLines
  else flatFileRd R n f

theorem flatCurrentRd_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (n f : Nat) : flatCurrentRd R n f = flatFileRd R n f := by
  rw [flatFileRd_eq I hR]
  unfold flatCurrentRd
  split
  · next hn =>
    rw [hR.head,readFlat_eq hR I _ (I.headOK (fileKey f)).1]
    unfold flatOf
    rw [(I.headIs n (hR.headIs.symm.trans hn)).2 (fileKey f)]
  · exact flatFileRd_eq I hR n f

def entryFrameRd (R : Rd) (frame : Option SnapshotFrame) (t : TabI)
    (n f : Nat) (ids : List Nat) : Option (List Nat) :=
  if R.headIs = some n then
    match frame with
    | some fr => if fr.parent = t.c ∧ fr.writes.contains (fileKey f) = false then
        some ids else flatCurrentRd R n f
    | none => flatCurrentRd R n f
  else flatCurrentRd R n f

theorem entryFrameRd_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (t : TabI) (ht : t.OK st)
    (n f : Nat) (ids : List Nat) (hm : t.m[f]? = some ids) :
    entryFrameRd R (snapshotFrame cache R) t n f ids = t.entry st n f ids := by
  rw [tabEntry_eq_flat ht n f ids hm]
  unfold entryFrameRd
  split
  · next hn =>
    cases hf : snapshotFrame cache R with
    | none => exact (flatCurrentRd_eq I hR n f).trans (flatFileRd_eq I hR n f)
    | some fr =>
      dsimp only
      split
      · next hw =>
        rw [frame_flat_eq hl I hR cache hc fr hf n f hn hw.2,hw.1,ht f ids hm]
      · exact (flatCurrentRd_eq I hR n f).trans (flatFileRd_eq I hR n f)
  · exact (flatCurrentRd_eq I hR n f).trans (flatFileRd_eq I hR n f)

#print axioms entryFrameRd_eq

def stepFrameL (R : Rd) (frame : Option SnapshotFrame) (t : TabI) (n : Nat) :
    List (Nat × List Nat) → Std.HashMap Nat (List Nat) → Std.HashMap Nat (List Nat)
  | [], m => m
  | (f,ids)::xs, m => stepFrameL R frame t n xs
      (match entryFrameRd R frame t n f ids with
       | some d => m.insert f d
       | none => m)

theorem stepFrameL_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (t : TabI) (ht : t.OK st) (n : Nat) :
    ∀ (xs : List (Nat × List Nat)) (m : Std.HashMap Nat (List Nat)),
      (∀ p ∈ xs, t.m[p.1]? = some p.2) →
      stepFrameL R (snapshotFrame cache R) t n xs m = t.stepL st n xs m := by
  intro xs
  induction xs with
  | nil => intro m h; rfl
  | cons p xs ih =>
    intro m h
    obtain ⟨f,ids⟩ := p
    simp only [stepFrameL,TabI.stepL]
    rw [entryFrameRd_eq hl I hR cache hc t ht n f ids (h _ List.mem_cons_self)]
    exact ih _ (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- Keep only line ids, reusing an old entry when the checked parent frame
proves that its file was not written. The hash-map insertion order is also
the canonical step's, so the result is equal as a complete TabI value. -/
def stepFrameRd (cache : KeyCache) (R : Rd) (t : TabI) (n : Nat) : TabI :=
  let frame := snapshotFrame cache R
  ⟨n,stepFrameL R frame t n t.m.toList {}⟩

theorem stepFrameRd_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (t : TabI) (ht : t.OK st) (n : Nat) :
    stepFrameRd cache R t n = t.step st n := by
  unfold stepFrameRd TabI.step
  exact congrArg (TabI.mk n) (stepFrameL_eq hl I hR cache hc t ht n t.m.toList {}
    (fun p hp => Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hp))

theorem stepFrameRd_ok {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (t : TabI) (ht : t.OK st) (n : Nat) :
    (stepFrameRd cache R t n).OK st := by
  rw [stepFrameRd_eq hl I hR cache hc t ht n]
  exact TabI.step_ok ht n

#print axioms stepFrameRd_eq
#print axioms stepFrameRd_ok

def flatBaseMatches (R : Rd) (on : Option ChangeId) (c : Nat) : Bool :=
  match on with
  | none => R.headIs == some c
  | some i => c == i

theorem flatBaseMatches_get {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (on : Option ChangeId) (c : Nat) (hm : flatBaseMatches R on c = true) :
    baseGetRd R on = st.snapAt c := by
  cases on with
  | none =>
    have hc : R.headIs = some c := eq_of_beq hm
    funext p
    exact (hR.head p).trans ((I.headIs c (hR.headIs.symm.trans hc)).2 p)
  | some i =>
    have hc : c = i := eq_of_beq hm
    subst i
    exact baseGetRd_eq hR I (some c)

def fileLinesTab (tab : Option TabI) (R : Rd) (on : Option ChangeId)
    (f : Nat) : Option (List (Nat × ByteArray)) :=
  match tab with
  | none => fileLinesARd R (baseGetRd R on (fileKey f))
  | some t =>
    if flatBaseMatches R on t.c then
      match t.m[f]? with
      | none => fileLinesARd R (baseGetRd R on (fileKey f))
      | some ids => ids.mapM fun x => (R.text x).map fun b => (x,b)
    else fileLinesARd R (baseGetRd R on (fileKey f))

theorem fileLinesTab_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (on : Option ChangeId) (f : Nat) :
    fileLinesTab tab R on f = fileLinesARd R (baseGetRd R on (fileKey f)) := by
  cases tab with
  | none => rfl
  | some t =>
    unfold fileLinesTab
    dsimp only
    split
    · next hm =>
      cases hi : t.m[f]? with
      | none => rfl
      | some ids =>
        rw [flatBaseMatches_get I hR on t.c hm]
        have he := fileLinesARd_eq hR (st.changeView t.c) rfl rfl f
        change fileLinesARd R (st.snapAt t.c (fileKey f)) = _ at he
        rw [he]
        unfold FView.fileLinesA
        change ids.mapM (fun x => (R.text x).map fun b => (x,b)) =
          (flatOf st t.c f).bind (fun ids => ids.mapM fun x => (st.texts[x]?).map fun b => (x,b))
        rw [ht t rfl f ids hi]
        have he : R.text = fun x => st.texts[x]? := funext hR.text
        rw [he]
        rfl
    · rfl

#print axioms fileLinesTab_eq

/-- Pure counterpart of the loaded daemon's setTab/stepTab choices. -/
def advanceFlatModel (st : FState) (tab : Option TabI) : Option TabI :=
  match st.main.back? with
  | none => tab
  | some n => match tab with
    | none => some (TabI.build st n)
    | some t => if n == t.c then some t else some (t.step st n)

def advanceFlatRd (cache : KeyCache) (R : Rd) (tab : Option TabI) : Option TabI :=
  match R.main.back? with
  | none => tab
  | some n => match tab with
    | none => some (buildFlatTab R n)
    | some t => if n == t.c then some t else some (stepFrameRd cache R t n)

theorem advanceFlatRd_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) :
    advanceFlatRd cache R tab = advanceFlatModel st tab := by
  unfold advanceFlatRd advanceFlatModel
  rw [hR.main]
  cases hn : st.main.back? with
  | none => rfl
  | some n =>
    cases tab with
    | none => dsimp only; rw [buildFlatTab_eq I hR]
    | some t =>
      dsimp only
      split
      · rfl
      · rw [stepFrameRd_eq hl I hR cache hc t (ht t rfl) n]

theorem advanceFlatRd_ok {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) :
    TabIFor st (advanceFlatRd cache R tab) := by
  rw [advanceFlatRd_eq hl I hR cache hc tab ht]
  unfold advanceFlatModel
  cases hn : st.main.back? with
  | none => exact ht
  | some n =>
    cases tab with
    | none =>
      intro t he
      cases he
      exact TabI.build_ok st n
    | some t =>
      dsimp only
      split
      · intro u he; cases he; exact ht t rfl
      · intro u he; cases he; exact TabI.step_ok (ht t rfl) n

theorem advanceFlatRd_main {R : Rd} {st : FState}
    (hR : R.Agrees st) (cache : KeyCache) (tab : Option TabI)
    (hm : ∀ t, tab = some t → t.c ∈ st.main.toList) :
    ∀ t, advanceFlatRd cache R tab = some t → t.c ∈ st.main.toList := by
  unfold advanceFlatRd
  rw [hR.main]
  cases hn : st.main.back? with
  | none => exact hm
  | some n =>
    have hnmem : n ∈ st.main.toList := by simpa using Array.mem_of_back? hn
    cases tab with
    | none => intro t he; cases he; exact hnmem
    | some t =>
      dsimp only
      split
      · next heq =>
        intro u he; cases he
        have hn' : n = t.c := eq_of_beq heq
        simpa [hn'] using hnmem
      · intro u he; cases he; exact hnmem

/-- The compact status basis may use the table published after a delivery,
under exactly the same validity contracts as the table step. -/
theorem basisTab_advanceFlatRd_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab)
    (n : ChangeId) :
    basisTab (advanceFlatRd cache R tab) R n = viewFilesBA (st.changeView n) :=
  basisTab_eq hR I (advanceFlatRd_ok hl I hR cache hc tab ht) n

#print axioms basisTab_advanceFlatRd_eq
#print axioms advanceFlatRd_eq
#print axioms advanceFlatRd_ok
#print axioms advanceFlatRd_main
end Mochi.Foot
