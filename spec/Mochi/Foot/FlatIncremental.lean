import Mochi.Foot.FlatParent

/-!
Advance a persisted historical flat table without rendering unchanged files.
Unlike `TabI.step`, the result is the complete canonical `buildFlatTab` value:
new live files are included, removed files disappear, and insertion order is
the batch builder's. The old sparse-table contract suffices for reuse.

Persistence and its stamp are owned separately. This module neither changes
their format nor confuses the historical last landing with the merged head.
-/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def incrementalFlatFile (R : Rd) (fr : Option FlatParent) (tab : Option TabI)
    (n f : Nat) : Option (List Nat) :=
  match tab with
  | none => flatCurrentRd R n f
  | some t => match t.m[f]? with
    | none => flatCurrentRd R n f
    | some ids => entryParentRd R fr t n f ids

theorem incrementalFlatFile_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab)
    (n f : Nat) :
    incrementalFlatFile R (flatParent cache R) tab n f = flatFileRd R n f := by
  cases tab with
  | none => exact flatCurrentRd_eq I hR n f
  | some t =>
    simp only [incrementalFlatFile]
    cases hm : t.m[f]? with
    | none => simpa only [hm] using flatCurrentRd_eq I hR n f
    | some ids =>
      simp only [hm]
      rw [entryParentRd_eq hl I hR cache hc t (ht t rfl) n f ids hm,
        tabEntry_eq_flat (ht t rfl) n f ids hm, flatFileRd_eq I hR]

/-- The file-order parameter may come from a certified historical tree cache.
The same order as `buildFlatTab` preserves exact hash-map equality. -/
def buildFlatIncrementalFiles (cache : KeyCache) (R : Rd) (tab : Option TabI)
    (n : Nat) (files : List Nat) : TabI :=
  let fr := flatParent cache R
  ⟨n, KeyEnv.buildMap (incrementalFlatFile R fr tab n) files⟩

def flatFilesRd (R : Rd) (n : Nat) : List Nat :=
  let tops := (readSnap R n treePath).treeOps.toList
  let files := match TreeK.flatten ⟨tops⟩ with | none => [] | some t => liveFiles tops t
  files.map (·.1)

theorem buildFlatIncrementalFiles_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab)
    (n : Nat) (files : List Nat) (hf : files = flatFilesRd R n) :
    buildFlatIncrementalFiles cache R tab n files = buildFlatTab R n := by
  have he : incrementalFlatFile R (flatParent cache R) tab n = flatFileRd R n :=
    funext (incrementalFlatFile_eq hl I hR cache hc tab ht n)
  rw [buildFlatIncrementalFiles, he, hf]
  rfl

def buildFlatIncremental (cache : KeyCache) (R : Rd) (tab : Option TabI) (n : Nat) : TabI :=
  buildFlatIncrementalFiles cache R tab n (flatFilesRd R n)

theorem buildFlatIncremental_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) (n : Nat) :
    buildFlatIncremental cache R tab n = buildFlatTab R n :=
  buildFlatIncrementalFiles_eq hl I hR cache hc tab ht n _ rfl

/-- Compact historical replay is only needed for the newly written files. -/
def buildFlatIncrementalKeys (cache : KeyCache) (R : Rd) (tab : Option TabI) (n : Nat) : TabI :=
  buildFlatIncremental cache (snapshotKeysReader cache R) tab n

theorem buildFlatIncrementalKeys_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) (n : Nat) :
    buildFlatIncrementalKeys cache R tab n = buildFlatTab R n := by
  rw [buildFlatIncrementalKeys, snapshotKeysReader_eq hl I hR cache hc]
  exact buildFlatIncremental_eq hl I hR cache hc tab ht n

def advanceFlatIncremental (cache : KeyCache) (R : Rd) (tab : Option TabI) : Option TabI :=
  match R.main.back? with
  | none => tab
  | some n => some (buildFlatIncrementalKeys cache R tab n)

/-- This equation targets the old complete builder, rather than identifying a
complete table with the older sparse `TabI.step` result. -/
theorem advanceFlatIncremental_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) :
    advanceFlatIncremental cache R tab =
      (match R.main.back? with | none => tab | some n => some (buildFlatTab R n)) := by
  unfold advanceFlatIncremental
  split
  · rfl
  · rw [buildFlatIncrementalKeys_eq hl I hR cache hc tab ht]

theorem advanceFlatIncremental_ok {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab) :
    TabIFor st (advanceFlatIncremental cache R tab) := by
  rw [advanceFlatIncremental_eq hl I hR cache hc tab ht]
  cases hn : R.main.back? with
  | none => exact ht
  | some n =>
    intro t he
    cases he
    rw [buildFlatTab_eq I hR]
    exact TabI.build_ok st n

/-- Retaining the canonical historical file order also avoids reading its tree
when a one-parent landing only changes line keys. The optional pair is an
in-memory input; no persistence layout is imposed here. -/
def flatFilesIncremental (cache : KeyCache) (R : Rd)
    (old : Option (Nat × List Nat)) (n : Nat) : List Nat :=
  match old, flatParent cache R with
  | some (c, files), some fr =>
    if n = fr.child ∧ fr.parent = c ∧ fr.writes.contains treePath = false then files
    else flatFilesRd R n
  | _, _ => flatFilesRd R n

theorem flatFilesIncremental_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old : Option (Nat × List Nat))
    (ho : ∀ c files, old = some (c, files) → files = flatFilesRd R c) (n : Nat) :
    flatFilesIncremental cache R old n = flatFilesRd R n := by
  unfold flatFilesIncremental
  cases hold : old with
  | none => rfl
  | some pair =>
    obtain ⟨c, files⟩ := pair
    cases hf : flatParent cache R with
    | none => rfl
    | some fr =>
      dsimp only
      split
      · next hw =>
        have he := flatParent_sound hl I hR cache hc fr hf treePath hw.2.2
        rw [ho c files hold]
        unfold flatFilesRd
        rw [show n = fr.child from hw.1, readSnap_eq hR I, readSnap_eq hR I,
          he, hw.2.1]
      · rfl

theorem flatSnapshot_extend {st next : FState} (I : st.Inv) {xs ys : List Bytes}
    (he : st.extend xs ys = .ok next) {c : ChangeId} (hc : c ∈ st.main.toList) :
    next.snapAt c = st.snapAt c := by
  unfold FState.extend at he
  cases hos : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs with
  | none => simp [hos] at he
  | some os =>
    simp only [hos] at he
    cases hrs : ys.mapM (Record.codec Codec.bytes).decode with
    | none => simp [hrs] at he
    | some rs =>
      simp only [hrs] at he
      have hm : MainIn {st with objs := os} := fun c hc => (I.mainSet c).2 hc
      have hs := replays_snaps rs he hm c hc
      funext p
      unfold FState.snapAt
      rw [hs]

/-- The historical file order, like the positive line table, survives append.
This is the frame needed to extend a persisted prefix, rather than treating
an exact-store head cache as an historical base cache. -/
theorem flatFilesRd_extend {R S : Rd} {st next : FState} (hR : R.Agrees st)
    (hS : S.Agrees next) (I : st.Inv) (Inext : next.Inv) {xs ys : List Bytes}
    (he : st.extend xs ys = .ok next) {c : ChangeId} (hc : c ∈ st.main.toList) :
    flatFilesRd S c = flatFilesRd R c := by
  unfold flatFilesRd
  rw [readSnap_eq hS Inext, readSnap_eq hR I, flatSnapshot_extend I he hc]

def buildFlatIncrementalMemo (cache : KeyCache) (R : Rd) (tab : Option TabI)
    (files : Option (Nat × List Nat)) (n : Nat) : TabI × List Nat :=
  let Q := snapshotKeysReader cache R
  let nextFiles := flatFilesIncremental cache Q files n
  (buildFlatIncrementalFiles cache Q tab n nextFiles, nextFiles)

theorem buildFlatIncrementalMemo_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) (ht : TabIFor st tab)
    (files : Option (Nat × List Nat))
    (hf : ∀ c fs, files = some (c, fs) → fs = flatFilesRd R c) (n : Nat) :
    buildFlatIncrementalMemo cache R tab files n = (buildFlatTab R n, flatFilesRd R n) := by
  unfold buildFlatIncrementalMemo
  rw [snapshotKeysReader_eq hl I hR cache hc]
  dsimp only
  rw [flatFilesIncremental_eq hl I hR cache hc files hf n,
    buildFlatIncrementalFiles_eq hl I hR cache hc tab ht n _ rfl]

#print axioms incrementalFlatFile_eq
#print axioms buildFlatIncrementalFiles_eq
#print axioms buildFlatIncremental_eq
#print axioms buildFlatIncrementalKeys_eq
#print axioms advanceFlatIncremental_eq
#print axioms advanceFlatIncremental_ok
#print axioms flatFilesIncremental_eq
#print axioms flatSnapshot_extend
#print axioms flatFilesRd_extend
#print axioms buildFlatIncrementalMemo_eq
end Mochi.Foot
