import Mochi.Foot.FlatSavedDelta

/-! A complete historical prefix, retained across daemon publications.  The
byte stamp is a shell provenance check, not a hash-injectivity assumption. -/
namespace Mochi.Foot.FlatBootReuse
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

abbrev Rows := List (Nat × List String × Option (List Nat))
abbrev SavedRows := ChangeId × Rows

def canonical (R : Rd) (c : ChangeId) : Rows :=
  flatRowsAt R c (flatSavedAt R c).files

def saved (r : SavedRows) : FlatSaved :=
  ⟨r.1, r.2.map (fun x => (x.1,x.2.1)), rowsMap (flatRowIds r.2)⟩

theorem saved_files (R : Rd) (c : ChangeId) :
    (saved (c,canonical R c)).files = flatPathsRd R c :=
  flatRowsAt_files R c _

theorem saved_ok {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) (c : ChangeId) :
    (saved (c,canonical R c)).tab.OK st := by
  apply tabOfRows_ok I hR
  intro f ids hf
  obtain ⟨r,hr,hf,hi⟩ := flatRowIds_mem hf
  rw [← hf, ← hi]
  exact flatRowsAt_ids R c _ r hr

def build (cache : KeyCache) (R : Rd) (old : Option SavedRows) (c : ChangeId) : SavedRows :=
  let fp := buildFlatSavedDeltaKeys cache R (old.map saved) c
  (c,flatSavedRows fp)

theorem build_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old : Option SavedRows)
    (ho : ∀ r, old = some r → r.2 = canonical R r.1) (c : ChangeId) :
    build cache R old c = (c,canonical R c) := by
  have ht : TabIFor st ((old.map saved).map FlatSaved.tab) := by
    intro t ht
    obtain ⟨r,hr,hr'⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨v,hv,hv'⟩ := Option.map_eq_some_iff.1 hr
    subst hr'
    subst hv'
    have he := ho v hv
    rcases v with ⟨n,rows⟩
    dsimp only at he
    rw [he]
    exact saved_ok I hR n
  have hf : ∀ fp, old.map saved = some fp → fp.files = flatPathsRd R fp.c := by
    intro fp hp
    obtain ⟨r,hr,he⟩ := Option.map_eq_some_iff.1 hp
    subst he
    have he := ho r hr
    rcases r with ⟨n,rows⟩
    dsimp only at he
    rw [he]
    exact saved_files R n
  rw [build,buildFlatSavedDeltaKeys_eq hl I hR cache hc (old.map saved) ht hf,
    flatSavedRows_eq]
  rfl

/-- A matching base is already the answer. Otherwise advance only the changed
files through the checked producer, including new files and negative rows. -/
def advance (cache : KeyCache) (R : Rd) (old : Option SavedRows) : Option SavedRows :=
  match R.main.back? with
  | none => none
  | some c => match old with
    | some r => if r.1 == c then some r else some (build cache R old c)
    | none => some (build cache R none c)

theorem advance_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old : Option SavedRows)
    (ho : ∀ r, old = some r → r.2 = canonical R r.1) :
    advance cache R old = R.main.back?.map (fun c => (c,canonical R c)) := by
  unfold advance
  cases hn : R.main.back? with
  | none => simp only [hn,Option.map_none]
  | some c =>
    simp only [hn,Option.map_some]
    cases hx : old with
    | none =>
      simp only [hx]
      rw [build_eq hl I hR cache hc none (by simp) c]
    | some r =>
      simp only [hx]
      split
      · next he =>
        have he : r.1 = c := eq_of_beq he
        have hr := ho r hx
        rcases r with ⟨n,rows⟩
        dsimp only at he hr
        subst n
        rw [hr]
      · rw [build_eq hl I hR cache hc (some r) (by simpa only [hx] using ho) c]

/-- Complete positive AND negative historical rows are immutable on append. -/
theorem canonical_extend {R S : Rd} {st next : FState}
    (hR : R.Agrees st) (hS : S.Agrees next) (I : st.Inv) (Inext : next.Inv)
    {xs ys : List Bytes} (he : st.extend xs ys = .ok next)
    {c : ChangeId} (hc : c ∈ st.main.toList) : canonical S c = canonical R c := by
  have hp : (flatSavedAt S c).files = (flatSavedAt R c).files := by
    change flatPathsRd S c = flatPathsRd R c
    unfold flatPathsRd
    rw [readSnap_eq hS Inext,readSnap_eq hR I,flatSnapshot_extend I he hc]
  unfold canonical flatRowsAt
  rw [hp]
  apply List.map_congr_left
  intro f _
  rw [flatFileRd_eq Inext hS,flatFileRd_eq I hR,flatOf_extend I Inext he hc]

#print axioms saved_files
#print axioms saved_ok
#print axioms build_eq
#print axioms advance_eq
#print axioms canonical_extend
end Mochi.Foot.FlatBootReuse
