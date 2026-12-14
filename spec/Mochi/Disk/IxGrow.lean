import Mochi.Disk.IxFile
import Mochi.Disk.IndexB
import Mochi.Impl.Fast.Proof.CkptPeek

/-!
# C31-G7: the locator and the index of a file that grew

`IxFile` keeps the locator right across an append (`LOK_extend`) and the index
with it (`ixWith_extend`), which is what the reads need. A boot that wants to
**keep** the locator and the index it wrote last time needs one equation more:
that `objLocs` of the grown file *is* `objLocs` of the old one followed by the
new frames' locations, so the rows it kept are the rows the file still has.

* `extract_append_left`, `decNatB_append`, `unframeLocB_append`: the bytes, the
  varint and one frame step below the old end read the same after an append.
* `readLocsB_split`: so the walk over the grown file is the walk over the old
  one followed by the walk from its end, for a file recovery keeps as it is
  (`validB`, checked at every boot).
* `objLocs_split`, `ixL_split`: the locator and the index of the grown file.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec

/-- Bytes below the old end read the same after an append. -/
theorem extract_append_left (ob y : ByteArray) {a b : Nat} (h : b ≤ ob.size) :
    (ob ++ y).extract a b = ob.extract a b := by
  apply BA.toList_inj
  rw [BA.toList_extract, BA.toList_extract, BA.toList_append]
  by_cases ha : a ≤ ob.size
  · rw [List.drop_append_of_le_length (by simpa using ha),
      List.take_append_of_le_length (by simp; omega)]
  · have : b - a = 0 := by omega
    rw [this]
    simp

/-- The varint below the old end decodes the same, at the same position. -/
theorem decNatB_append {ob : ByteArray} (y : ByteArray) {i n j : Nat} (hi : i ≤ ob.size)
    (h : BCodec.decNatB ob i = some (n, j)) : BCodec.decNatB (ob ++ y) i = some (n, j) := by
  obtain ⟨h1, h2⟩ := decNatB_drop ob i hi
  rw [h1] at h
  cases hd : decNat (ob.toList.drop i) with
  | none => rw [hd] at h; cases h
  | some p =>
    obtain ⟨n', r⟩ := p
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hn, hj⟩ := h
    have hsuf : r <:+ ob.toList := h2 _ hd
    have hrl : r.length ≤ ob.size := by
      have := hsuf.length_le
      simpa using this
    have hi' : i ≤ (ob ++ y).size := by simp; omega
    obtain ⟨h1', _⟩ := decNatB_drop (ob ++ y) i hi'
    rw [h1']
    have hdrop : (ob ++ y).toList.drop i = ob.toList.drop i ++ y.toList := by
      rw [BA.toList_append, List.drop_append_of_le_length (by simpa using hi)]
    rw [hdrop, decNat_append y.toList hd]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    refine ⟨hn, ?_⟩
    have : (ob ++ y).size = ob.size + y.size := by simp
    rw [this, ← hj]
    simp only [List.length_append, BA.length_toList]
    omega

/-- One frame step below the old end is the same step after an append. -/
theorem unframeLocB_append {ob : ByteArray} (y : ByteArray) {i : Nat} {q : Nat × Nat} {k : Nat}
    (hi : i ≤ ob.size) (h : unframeLocB ob i = some (q, k)) :
    unframeLocB (ob ++ y) i = some (q, k) := by
  have hk : i < k ∧ k ≤ ob.size := by
    refine unframeB_lt (p := ob.extract q.1 (q.1 + q.2)) ?_
    rw [unframeB_loc, h]
    rfl
  unfold unframeLocB at h ⊢
  cases hd : BCodec.decNatB ob i with
  | none => rw [hd] at h; cases h
  | some nj =>
    obtain ⟨n, j⟩ := nj
    rw [hd] at h
    simp only at h
    split at h
    · rename_i hc
      cases h
      rw [decNatB_append y hi hd]
      simp only
      rw [extract_append_left ob y (by omega), extract_append_left ob y (by omega)]
      simp only [hc, ↓reduceIte]
    · cases h

/-! ## The walk over a grown file -/

/-- Where the walk from `i` stops: for a file recovery keeps as it is, the walk
from 0 stops exactly at its end (`validB`). -/
def walkEnd (ob : ByteArray) (i : Nat) : Nat := (readFramesB ob i).2

theorem walkEnd_step {ob : ByteArray} {i : Nat} {q : Nat × Nat} {k : Nat}
    (h : unframeLocB ob i = some (q, k)) : walkEnd ob i = walkEnd ob k := by
  have hu : unframeB ob i = some (ob.extract q.1 (q.1 + q.2), k) := by
    rw [unframeB_loc, h]; rfl
  unfold walkEnd
  rw [readFramesB]
  split
  · rename_i p k' heq
    rw [hu] at heq
    cases heq
    rfl
  · rename_i heq
    rw [hu] at heq
    cases heq

theorem walkEnd_none {ob : ByteArray} {i : Nat} (h : unframeLocB ob i = none) :
    walkEnd ob i = i := by
  have hu : unframeB ob i = none := by rw [unframeB_loc, h]; rfl
  unfold walkEnd
  rw [readFramesB]
  split
  · rename_i p k' heq
    rw [hu] at heq
    cases heq
  · rfl

/-- The walk over the grown file is the old walk from `i`, then the walk from
the old end, for a file whose own walk from `i` stops exactly at its end. The
fuel `n` bounds how much of the file is left (`readLocsB` walks forward, so the
induction counts down from the end). -/
theorem readLocsB_split_fuel {ob : ByteArray} (y : ByteArray) :
    ∀ n i, ob.size - i ≤ n → i ≤ ob.size → walkEnd ob i = ob.size →
      readLocsB (ob ++ y) i = readLocsB ob i ++ readLocsB (ob ++ y) ob.size := by
  intro n
  induction n with
  | zero =>
    intro i hn hi hw
    have hie : i = ob.size := by omega
    subst hie
    have hnone : unframeLocB ob ob.size = none := by
      cases h : unframeLocB ob ob.size with
      | none => rfl
      | some qk =>
        obtain ⟨q, k⟩ := qk
        have hk : ob.size < k ∧ k ≤ ob.size := by
          refine unframeB_lt (p := ob.extract q.1 (q.1 + q.2)) ?_
          rw [unframeB_loc, h]; rfl
        omega
    have hnil : readLocsB ob ob.size = [] := by
      rw [readLocsB]
      split
      · rename_i q k heq; rw [hnone] at heq; cases heq
      · rfl
    rw [hnil, List.nil_append]
  | succ n ih =>
    intro i hn hi hw
    cases h : unframeLocB ob i with
    | none =>
      have hie : i = ob.size := by rw [← hw, walkEnd_none h]
      subst hie
      have hnil : readLocsB ob ob.size = [] := by
        rw [readLocsB]
        split
        · rename_i q k heq; rw [h] at heq; cases heq
        · rfl
      rw [hnil, List.nil_append]
    | some qk =>
      obtain ⟨q, k⟩ := qk
      have hk : i < k ∧ k ≤ ob.size := by
        refine unframeB_lt (p := ob.extract q.1 (q.1 + q.2)) ?_
        rw [unframeB_loc, h]; rfl
      have hstep := unframeLocB_append y hi h
      have hrec := ih k (by omega) hk.2 (by rw [← walkEnd_step h]; exact hw)
      have hl : readLocsB (ob ++ y) i = q :: readLocsB (ob ++ y) k := by
        rw [readLocsB]
        split
        · rename_i q' k' heq; rw [hstep] at heq; cases heq; rfl
        · rename_i heq; rw [hstep] at heq; cases heq
      have hr : readLocsB ob i = q :: readLocsB ob k := by
        rw [readLocsB]
        split
        · rename_i q' k' heq; rw [h] at heq; cases heq; rfl
        · rename_i heq; rw [h] at heq; cases heq
      rw [hl, hr, List.cons_append, hrec]

/-- **The walk over the grown file is the old walk, then the walk from the old
end.** -/
theorem readLocsB_split {ob : ByteArray} (y : ByteArray) (hw : walkEnd ob 0 = ob.size) :
    readLocsB (ob ++ y) 0 = readLocsB ob 0 ++ readLocsB (ob ++ y) ob.size :=
  readLocsB_split_fuel y ob.size 0 (by omega) (Nat.zero_le _) hw

/-- A file that recovery keeps as it is is walked to its end. -/
theorem walkEnd_of_validB {ob : ByteArray} (hv : validB ob = true) : walkEnd ob 0 = ob.size := by
  have hval := (validB_iff ob).1 hv
  have hps : ob.toList = frames (readFrames ob.toList).1 := by
    unfold Crash.valid at hval; exact hval.symm
  have hsnd : (readFrames ob.toList).2 = [] := by
    have hfa := readFrames_append (readFrames ob.toList).1 []
    rw [List.append_nil, ← hps, readFrames_nil] at hfa
    exact congrArg Prod.snd hfa
  have h := (readFramesB_eq ob 0 (Nat.zero_le _)).1
  rw [List.drop_zero] at h
  have h2 : ob.toList.drop (readFramesB ob 0).2 = (readFrames ob.toList).2 := congrArg Prod.snd h
  have hdrop : ob.toList.drop (readFramesB ob 0).2 = [] := by rw [h2, hsnd]
  have hlen := congrArg List.length hdrop
  simp only [List.length_drop, List.length_nil, BA.length_toList] at hlen
  have hle := (readFramesB_eq ob 0 (Nat.zero_le _)).2
  unfold walkEnd
  omega

/-- **The locator of the grown file**: the old rows, then the new frames'. -/
theorem objLocs_split {ob : ByteArray} (hv : validB ob = true) (y : ByteArray) :
    objLocs (ob ++ y) = objLocs ob ++ locsFrom (ob ++ y) ob.size := by
  have hsplit := readLocsB_split (ob := ob) y (walkEnd_of_validB hv)
  have hmap : (readLocsB ob 0).map
        (fun q => (objHashB ((ob ++ y).extract q.1 (q.1 + q.2)), q.1, q.2)) =
      (readLocsB ob 0).map (fun q => (objHashB (ob.extract q.1 (q.1 + q.2)), q.1, q.2)) :=
    List.map_congr_left fun q hq => by
      rw [extract_append_left ob y (readLocsB_bound ob 0 q hq)]
  rw [objLocs_eq (ob ++ y), objLocs_eq ob]
  unfold locsFrom
  rw [hsplit, List.map_append, hmap]

/-- **The index of the grown files**: the old index, then the new records'
entries. The old store having loaded is what says every old `submit` names a
stored object (`Resolved`), so the old entries are unchanged. -/
theorem ixL_split {ob₀ y lb₀ lb : ByteArray} {st₀ : FState} {rs2 : List (Record Cli.Hash)}
    (hv : validB ob₀ = true) (hl : FState.loadB ob₀ lb₀ = .ok st₀)
    (hrs : (readRecords Codec.bytes lb.toList).1.getD [] =
      (readRecords Codec.bytes lb₀.toList).1.getD [] ++ rs2) :
    ixL (ob₀ ++ y) lb = ixL ob₀ lb₀ ++ ixWith (ob₀ ++ y) (objLocs (ob₀ ++ y)) rs2 := by
  have hlL := hl
  rw [loadB_eq] at hlL
  have hres := resolved_load hlL
  unfold ixL ixOf
  rw [hrs, objLocs_split hv y, ixWith_extend (LOK_base ob₀) hres rs2, ← objLocs_split hv y]

/-! ## The locator and the index, kept and extended

A boot that keeps the writer tables can keep the locator and the index with
them: both are written beside the tables as entry files (`encEntries`, whose
round trip is `readEntries_enc`), and the only work left for the boot is the
frames and the records after the covered prefix. That is where the rest of the
boot went: `objLocs` hashes every frame of the objects file, and `ixWithB`
decodes every change to read its id. -/

/-- **The locator kept, extended over the new frames, is the grown file's.** -/
theorem locs_kept {ob₀ y : ByteArray} (hv : validB ob₀ = true)
    {locs₀ : List (Cli.Hash × Nat × Nat)} (h₀ : locs₀ = objLocs ob₀) :
    locs₀ ++ locsFrom (ob₀ ++ y) ob₀.size = objLocs (ob₀ ++ y) := by
  rw [h₀, ← objLocs_split hv]

/-- **The index kept, extended over the new records, is the grown files'.** -/
theorem ix_kept {ob₀ y lb₀ lb : ByteArray} {st₀ : FState} {ix₀ : List (ChangeId × Nat × Nat)}
    {rs2 : List (Record Cli.Hash)} (hv : validB ob₀ = true)
    (hl : FState.loadB ob₀ lb₀ = .ok st₀)
    (hrs : (readRecords Codec.bytes lb.toList).1.getD [] =
      (readRecords Codec.bytes lb₀.toList).1.getD [] ++ rs2)
    (h₀ : ix₀ = ixL ob₀ lb₀) :
    ix₀ ++ ixWith (ob₀ ++ y) (objLocs (ob₀ ++ y)) rs2 = ixL (ob₀ ++ y) lb := by
  rw [h₀, ← ixL_split hv hl hrs]

#print axioms objLocs_split
#print axioms ixL_split
#print axioms locs_kept
#print axioms ix_kept

end Mochi.Disk
