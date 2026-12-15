import Mochi.Foot.FlatDelta
import Mochi.Foot.FlatStore

/-! Advance Gates's existing saved object, keeping its complete ordered paths
as well as positive line IDs. The persistence layout and old builders stay
unchanged. A historical tree is reused only under the proved no-write frame. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def flatPathsRd (R : Rd) (n : Nat) : List (Nat × List String) :=
  let tops := (readSnap R n treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with | none => [] | some t => liveFiles tops t

theorem flatPathsRd_saved (R : Rd) (n : Nat) : flatPathsRd R n = (flatSavedAt R n).files := rfl

def flatPathsIncremental (cache : KeyCache) (R : Rd) (old : Option FlatSaved) (n : Nat) :
    List (Nat × List String) :=
  match old,flatParent cache R with
  | some fp,some fr =>
    if n = fr.child ∧ fr.parent = fp.c ∧ fr.writes.contains treePath = false then fp.files
    else flatPathsRd R n
  | _,_ => flatPathsRd R n

theorem flatPathsIncremental_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old : Option FlatSaved)
    (ho : ∀ fp, old = some fp → fp.files = flatPathsRd R fp.c) (n : Nat) :
    flatPathsIncremental cache R old n = flatPathsRd R n := by
  unfold flatPathsIncremental
  cases hold : old with
  | none => rfl
  | some fp =>
    cases hf : flatParent cache R with
    | none => rfl
    | some fr =>
      dsimp only
      split
      · next hw =>
        have he := flatParent_sound hl I hR cache hc fr hf treePath hw.2.2
        rw [ho fp hold]
        unfold flatPathsRd
        rw [hw.1,readSnap_eq hR I,readSnap_eq hR I,he,hw.2.1]
      · rfl

def buildFlatSavedDelta (cache : KeyCache) (R : Rd) (old : Option FlatSaved) (n : Nat) : FlatSaved :=
  let files := flatPathsIncremental cache R old n
  let tab := buildFlatDeltaFiles cache R (old.map FlatSaved.tab) n (files.map Prod.fst)
  ⟨n,files,tab.m⟩

theorem buildFlatSavedDelta_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old : Option FlatSaved)
    (ht : TabIFor st (old.map FlatSaved.tab))
    (ho : ∀ fp, old = some fp → fp.files = flatPathsRd R fp.c) (n : Nat) :
    buildFlatSavedDelta cache R old n = flatSavedAt R n := by
  have hp := flatPathsIncremental_eq hl I hR cache hc old ho n
  have hf : (flatPathsRd R n).map Prod.fst = flatFilesRd R n := rfl
  have hm := congrArg TabI.m (buildFlatDeltaFiles_eq hl I hR cache hc (old.map FlatSaved.tab) ht
    n ((flatPathsRd R n).map Prod.fst) hf)
  unfold buildFlatSavedDelta
  rw [hp]
  dsimp only
  rw [hm]
  rfl

def buildFlatSavedDeltaKeys (cache : KeyCache) (R : Rd) (old : Option FlatSaved) (n : Nat) : FlatSaved :=
  buildFlatSavedDelta cache (snapshotKeysReader cache R) old n

theorem buildFlatSavedDeltaKeys_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old : Option FlatSaved)
    (ht : TabIFor st (old.map FlatSaved.tab))
    (ho : ∀ fp, old = some fp → fp.files = flatPathsRd R fp.c) (n : Nat) :
    buildFlatSavedDeltaKeys cache R old n = flatSavedAt R n := by
  rw [buildFlatSavedDeltaKeys,snapshotKeysReader_eq hl I hR cache hc]
  exact buildFlatSavedDelta_eq hl I hR cache hc old ht ho n

def advanceFlatSavedDelta (cache : KeyCache) (R : Rd) (old : Option FlatSaved) : Option FlatSaved :=
  match R.main.back? with
  | none => old
  | some n => some (buildFlatSavedDeltaKeys cache R old n)

theorem advanceFlatSavedDelta_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old : Option FlatSaved)
    (ht : TabIFor st (old.map FlatSaved.tab))
    (ho : ∀ fp, old = some fp → fp.files = flatPathsRd R fp.c) :
    advanceFlatSavedDelta cache R old =
      (match R.main.back? with | none => old | some n => some (flatSavedAt R n)) := by
  unfold advanceFlatSavedDelta
  split
  · rfl
  · rw [buildFlatSavedDeltaKeys_eq hl I hR cache hc old ht ho]

/-- Encode a complete canonical table without reading the historical graphs
again. Missing positive entries remain `none`, as in the saved-row schema.
This is for the complete producer output, not an arbitrary sparse decoded map. -/
def flatSavedRows (fp : FlatSaved) : List (Nat × List String × Option (List Nat)) :=
  fp.files.map fun x => (x.1,x.2,fp.m[x.1]?)

theorem flatSavedRows_eq (R : Rd) (n : Nat) :
    flatSavedRows (flatSavedAt R n) = flatRowsAt R n (flatSavedAt R n).files := by
  unfold flatSavedRows flatRowsAt
  apply List.map_congr_left
  intro x hx
  have hm : x.1 ∈ (flatSavedAt R n).files.map Prod.fst := List.mem_map.2 ⟨x,hx,rfl⟩
  have he : (flatSavedAt R n).m[x.1]? = flatFileRd R n x.1 := KeyEnv.buildMap_mem (flatFileRd R n) hm
  rw [he]

theorem buildFlatSavedDelta_rows_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old : Option FlatSaved)
    (ht : TabIFor st (old.map FlatSaved.tab))
    (ho : ∀ fp, old = some fp → fp.files = flatPathsRd R fp.c) (n : Nat) :
    flatSavedRows (buildFlatSavedDelta cache R old n) =
      flatRowsAt R n (buildFlatSavedDelta cache R old n).files := by
  rw [buildFlatSavedDelta_eq hl I hR cache hc old ht ho]
  exact flatSavedRows_eq R n

#print axioms flatPathsIncremental_eq
#print axioms buildFlatSavedDelta_eq
#print axioms buildFlatSavedDeltaKeys_eq
#print axioms advanceFlatSavedDelta_eq
#print axioms flatSavedRows_eq
#print axioms buildFlatSavedDelta_rows_eq
end Mochi.Foot
