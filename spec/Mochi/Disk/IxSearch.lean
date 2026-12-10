import Mochi.Disk.ObjB

/-!
# C27 S1 M3: finding a change in the mapped index by binary search

The writer checks once that the index's ids increase strictly in store order
(they do on every store `mochi` makes; Cove's and Mochi's are 1..n) and then
writes the table under a second magic, `tabMagicS`. The reader binary-searches a
table with that magic (about `log2 n` cell reads) and scans any other.

* `encTM_cell`, `encTM_count`, `encTM_magic`: the cells, count and magic of a
  table written with any magic read back as written.
* `bsearch_eq`: on cells of a list whose ids increase strictly, the binary
  search finds what `find?` finds.
* `changeAtMS_eq`: the read through the mapped files is `changeAt` over the
  objects file's bytes and the index, whichever magic the writer chose (so, by
  `changeAt_eq`, the loaded state's change).
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Codec

/-- The magic of a table whose ids (cell `3k`) increase strictly. -/
def tabMagicS : Nat := tabMagic + 1

/-- A table under magic `mg`. -/
def encTM (mg : Nat) (cs : List Nat) : ByteArray := (u64s mg ++ u64s cs.length ++ bodyT cs).toByteArray

theorem encTM_cell (mg : Nat) {cs : List Nat} (hf : Fits cs) {c : Nat} (hc : c < cs.length) :
    rdU64 (encTM mg cs) (16 + 8 * c) = cs[c] := by
  have hd := bodyT_drop cs c
  have e : bodyT cs = (bodyT cs).take (8 * c) ++ (u64s cs[c] ++ bodyT (cs.drop (c + 1))) := by
    conv => lhs; rw [← List.take_append_drop (8 * c) (bodyT cs)]
    rw [hd, List.drop_eq_getElem_cons hc]
    rfl
  have hl : (u64s mg ++ u64s cs.length ++ (bodyT cs).take (8 * c)).length = 16 + 8 * c := by
    simp [u64s_length, bodyT_length]; omega
  have h : (encTM mg cs).toList = (u64s mg ++ u64s cs.length ++ (bodyT cs).take (8 * c)) ++ u64s cs[c] ++
      bodyT (cs.drop (c + 1)) := by
    unfold encTM
    rw [BA.toList_toByteArray]
    conv => lhs; rw [e]
    simp only [List.append_assoc]
  rw [← hl, rdU64_of h]
  exact Nat.mod_eq_of_lt (hf _ (List.getElem_mem hc))

theorem encTM_count (mg : Nat) {cs : List Nat} (hn : cs.length < 256 ^ 8) :
    rdU64 (encTM mg cs) 8 = cs.length := by
  have h : (encTM mg cs).toList = u64s mg ++ u64s cs.length ++ bodyT cs := by
    unfold encTM; rw [BA.toList_toByteArray]
  have := rdU64_of (pre := u64s mg) h
  rw [u64s_length] at this
  rw [this, Nat.mod_eq_of_lt hn]

theorem encTM_magic (mg : Nat) (hm : mg < 256 ^ 8) (cs : List Nat) : rdU64 (encTM mg cs) 0 = mg := by
  have h : (encTM mg cs).toList = [] ++ u64s mg ++ (u64s cs.length ++ bodyT cs) := by
    unfold encTM; rw [BA.toList_toByteArray]; simp
  have := rdU64_of h
  simp only [List.length_nil] at this
  rw [this, Nat.mod_eq_of_lt hm]

/-! ## Binary search -/

/-- Search rows `[lo, hi)` for id `i` (cell `3k`), at most `fuel` steps. -/
def bsearch (cell : Nat → Nat) (i : ChangeId) : Nat → Nat → Nat → Option (Nat × Nat)
  | _, _, 0 => none
  | lo, hi, f + 1 =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let v := cell (3 * mid)
      if v == i then some (cell (3 * mid + 1), cell (3 * mid + 2))
      else if v < i then bsearch cell i (mid + 1) hi f
      else bsearch cell i lo mid f
    else none

/-- The ids of `l` increase strictly. -/
def StrictIds (l : List (ChangeId × Nat × Nat)) : Prop :=
  ∀ a b (hab : a < b) (hb : b < l.length), l[a].1 < l[b].1

theorem find_none_of {l : List (ChangeId × Nat × Nat)} {i : ChangeId}
    (h : ∀ k (hk : k < l.length), l[k].1 ≠ i) : l.find? (·.1 == i) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  simpa using h k hk

theorem find_some_of {l : List (ChangeId × Nat × Nat)} (hs : StrictIds l) {m : Nat} (hm : m < l.length) :
    l.find? (·.1 == l[m].1) = some l[m] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, m, hm, rfl, fun j hj => ?_⟩
  simpa using Nat.ne_of_lt (hs j m hj hm)

theorem bsearch_eq (cell : Nat → Nat) (i : ChangeId) (l : List (ChangeId × Nat × Nat)) (hs : StrictIds l)
    (H : ∀ m (hm : m < l.length), cell (3 * m) = l[m].1 ∧ cell (3 * m + 1) = l[m].2.1 ∧
      cell (3 * m + 2) = l[m].2.2) :
    ∀ (f lo hi : Nat), hi ≤ l.length → hi - lo ≤ f →
      (∀ k (hk : k < l.length), k < lo → l[k].1 < i) →
      (∀ k (hk : k < l.length), hi ≤ k → i < l[k].1) →
      bsearch cell i lo hi f = (l.find? (·.1 == i)).map (·.2) := by
  have mono : ∀ a b (hab : a ≤ b) (hb : b < l.length), l[a].1 ≤ l[b].1 := by
    intro a b hab hb
    rcases Nat.lt_or_eq_of_le hab with h | rfl
    · exact Nat.le_of_lt (hs a b h hb)
    · exact Nat.le_refl _
  have none_case : ∀ lo hi, hi ≤ lo → (∀ k (hk : k < l.length), k < lo → l[k].1 < i) →
      (∀ k (hk : k < l.length), hi ≤ k → i < l[k].1) → l.find? (·.1 == i) = none := by
    intro lo hi hle hlo hhi
    apply find_none_of
    intro k hk
    by_cases h : k < lo
    · exact Nat.ne_of_lt (hlo k hk h)
    · exact (Nat.ne_of_lt (hhi k hk (by omega))).symm
  intro f
  induction f with
  | zero =>
    intro lo hi _ hf hlo hhi
    rw [none_case lo hi (by omega) hlo hhi]; rfl
  | succ f ih =>
    intro lo hi hh hf hlo hhi
    unfold bsearch
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      have hmid : (lo + hi) / 2 < l.length := by omega
      obtain ⟨h1, h2, h3⟩ := H _ hmid
      rw [h1, h2, h3]
      by_cases heq : l[(lo + hi) / 2].1 = i
      · simp only [heq, BEq.rfl, ↓reduceIte]
        rw [← heq, find_some_of hs hmid]; rfl
      · have hb : (l[(lo + hi) / 2].1 == i) = false := by simpa using heq
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hv : l[(lo + hi) / 2].1 < i
        · simp only [hv, decide_true, ↓reduceIte]
          apply ih _ _ hh (by omega) _ hhi
          intro k hk hk2
          exact Nat.lt_of_le_of_lt (mono k ((lo + hi) / 2) (by omega) hmid) hv
        · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply ih _ _ (by omega) (by omega) hlo
          intro k hk hk2
          have hgt : i < l[(lo + hi) / 2].1 := Nat.lt_of_le_of_ne (Nat.not_lt.1 hv) (Ne.symm heq)
          exact Nat.lt_of_lt_of_le hgt (mono ((lo + hi) / 2) k hk2 hk)
    · simp only [hlt, ↓reduceIte]
      rw [none_case lo hi (by omega) hlo hhi]; rfl

/-! ## The index file and its reader -/

/-- Do the ids increase strictly (checked by the writer). -/
def strictIdsB : List (ChangeId × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => a.1 < b.1 && strictIdsB (b :: l)

theorem strictIdsB_sound : ∀ l, strictIdsB l = true → StrictIds l
  | [], _ => fun a b _ hb => absurd hb (by simp)
  | [_], _ => fun a b hab hb => absurd hb (by simp; omega)
  | x :: y :: l, h => by
    simp only [strictIdsB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictIdsB_sound (y :: l) h.2
    intro a b hab hb
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        cases b with
        | zero => simpa using h.1
        | succ b =>
          have := ih 0 (b + 1) (by omega) (by simp at hb ⊢; omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
          exact Nat.lt_trans h.1 this
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.getElem_cons_succ]
        exact ih a b (by omega) (by simp at hb ⊢; omega)

/-- **The index file**: sorted magic when the ids increase strictly. -/
def encIx (ix : List (ChangeId × Nat × Nat)) : ByteArray :=
  encTM (if strictIdsB ix then tabMagicS else tabMagic) (ixCells ix)

/-- Find a change's position: binary search under the sorted magic, else a scan. -/
def lookupM (xm : Mmap) (i : ChangeId) : Option (Nat × Nat) :=
  let rows := xm.u64 8 / 3
  if xm.u64 0 == tabMagicS then bsearch (cellM xm) i 0 rows (rows + 1)
  else scanIx (cellM xm) i 0 rows

/-- **One change through the mapped files.** -/
def changeAtMS (om xm : Mmap) (i : ChangeId) : Option CObj :=
  (lookupM xm i).bind fun p => decodeB cobjB (om.slice p.1 p.2)

theorem changeAtMS_eq {om xm : Mmap} {ob : ByteArray} {ix : List (ChangeId × Nat × Nat)}
    (ho : om.model = ob) (hx : xm.model = encIx ix) (hf : Fits (ixCells ix))
    (hn : (ixCells ix).length < 256 ^ 8) (i : ChangeId) :
    changeAtMS om xm i = changeAt ob ix i := by
  have hmag : tabMagic < 256 ^ 8 := by unfold tabMagic; decide
  have hmagS : tabMagicS < 256 ^ 8 := by unfold tabMagicS tabMagic; decide
  have hne : tabMagic ≠ tabMagicS := by unfold tabMagicS; omega
  have hcnt : xm.u64 8 / 3 = ix.length := by
    unfold Mmap.u64; rw [hx]; unfold encIx; rw [encTM_count _ hn, ixCells_length]; omega
  have hcell : ∀ c (hc : c < (ixCells ix).length), cellM xm c = (ixCells ix)[c] := by
    intro c hc; unfold cellM Mmap.u64; rw [hx]; unfold encIx; exact encTM_cell _ hf hc
  have H : ∀ m (hm : m < ix.length), cellM xm (3 * m) = ix[m].1 ∧
      cellM xm (3 * m + 1) = ix[m].2.1 ∧ cellM xm (3 * m + 2) = ix[m].2.2 := by
    intro m hm
    have hl := ixCells_length ix
    obtain ⟨g1, g2, g3⟩ := ixCells_get ix m hm
    refine ⟨?_, ?_, ?_⟩
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g1)
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g2)
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g3)
  have hlook : lookupM xm i = (ix.find? (·.1 == i)).map (·.2) := by
    unfold lookupM
    simp only [hcnt]
    have hm0 : xm.u64 0 = if strictIdsB ix then tabMagicS else tabMagic := by
      unfold Mmap.u64; rw [hx]; unfold encIx
      split <;> exact encTM_magic _ (by assumption) _
    rw [hm0]
    by_cases hs : strictIdsB ix = true
    · simp only [hs, ↓reduceIte, BEq.rfl]
      exact bsearch_eq (cellM xm) i ix (strictIdsB_sound ix hs) H _ 0 _ (Nat.le_refl _) (by omega)
        (fun k _ hk => absurd hk (Nat.not_lt_zero _)) (fun k hk hk2 => absurd hk (by omega))
    · have hb : (tabMagic == tabMagicS) = false := by simpa using hne
      simp only [hs, Bool.false_eq_true, ↓reduceIte, hb]
      exact scanIx_eq (cellM xm) i ix 0 (by simpa using H)
  unfold changeAtMS changeAt
  rw [hlook]
  cases ix.find? (·.1 == i) with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.bind_some]
    rw [decodeB_eq]
    simp only [Mmap.slice, ho]
    rfl

end Mochi.Disk
