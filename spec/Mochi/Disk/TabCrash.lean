import Mochi.Disk.IxSearch
import Mochi.Crash.Proof.Basic

/-!
# C27 S1 M6: a table file across landings and crashes (Mochi/Crash's model)

A table file is `encT cs`: a 16-byte header (magic, cell count) and the cells.
Per landing the writer appends the new cells at the end of the file, `fsync`s
it, then rewrites the count at offset 8 (C27-S1-D2 (A); the count a reader
trusts comes from the stamp, written after the `fsync`). Recovery, under the
store lock before any mapping, truncates the file to the stamp's cells and
rewrites the count.

`Covers cs b`: `b` has the magic in `[0, 8)` and the cells `cs` from byte 16;
the count bytes and anything past the cells may be anything.

* `apply_covers`, `persist_covers`: an operation that writes only in the count
  bytes or past the cells (a truncation only past them) keeps `Covers`, and so
  does anything a crash or failed `fsync` persists of a list of them.
* `append_covers`: appending the new cells' bytes at the end of a file that is
  exactly the old table covers the grown cell list.
* `recover_eq`: truncating a covered file to its cells and writing the count
  gives exactly `encT cs`: the table rebuilt from those cells.
* `tabInv_step`, `tabInv_crash`: in the file-system model, `TabInv f cs` (the
  file `f` exists durably, its durable and cached bytes cover `cs`, and its
  pending operations only touch the count or past the cells) is kept by every
  call the writer and recovery make on `f` (append, a count write, `fsync`,
  truncation past the cells) and by any call on other names, and by any crash.
* `tabInv_grow`: after the new cells were appended in full to an exact file
  and `fsync` returned `ok`, `TabInv f (cs ++ cs2)` holds; from then on the stamp
  may name the grown table.
-/

namespace Mochi.Disk

open Mochi.Crash Mochi.Crash.Proof

/-! ## Bytes -/

/-- `b` holds the magic and the cells `cs` (count bytes and tail: anything). -/
def Covers (cs : List Nat) (b : Bytes) : Prop :=
  (∀ p, p < 8 → b[p]? = (u64s tabMagic)[p]?) ∧ (∀ p, p < 8 * cs.length → b[16 + p]? = (bodyT cs)[p]?)

/-- An operation that touches only the count bytes, or only past `k` cells. -/
def Outside (k : Nat) : FOp → Prop
  | .write off d => (8 ≤ off ∧ off + d.length ≤ 16) ∨ 16 + 8 * k ≤ off
  | .trunc n => 16 + 8 * k ≤ n

theorem covers_len {cs : List Nat} {b : Bytes} (h : Covers cs b) : 16 + 8 * cs.length ≤ b.length ∨ cs = [] := by
  rcases cs with _ | ⟨c, cs⟩
  · exact Or.inr rfl
  · left
    have hp := h.2 (8 * (c :: cs).length - 1) (by simp; omega)
    have hl : 8 * (c :: cs).length - 1 < (bodyT (c :: cs)).length := by rw [bodyT_length]; simp; omega
    rw [List.getElem?_eq_getElem hl] at hp
    have := (List.getElem?_eq_some_iff.1 hp).1
    simp at this ⊢; omega

theorem covers_len8 {cs : List Nat} {b : Bytes} (h : Covers cs b) : 8 ≤ b.length := by
  have hp := h.1 7 (by omega)
  have hl : 7 < (u64s tabMagic).length := by rw [u64s_length]; omega
  rw [List.getElem?_eq_getElem hl] at hp
  have := (List.getElem?_eq_some_iff.1 hp).1
  omega

/-- A write leaves the bytes it does not cover. -/
theorem write_get (off : Nat) (d b : Bytes) (p : Nat) (hp : p < b.length)
    (ho : p < off ∨ off + d.length ≤ p) : ((FOp.write off d).apply b)[p]? = b[p]? := by
  simp only [FOp.apply]
  rcases ho with ho | ho
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt ho,
      List.getElem?_append_left hp]
  · have h1 : (List.take off (b ++ List.replicate (off - b.length) 0) ++ d).length = off + d.length := by
      simp; omega
    rw [List.getElem?_append_right (by omega), h1, List.getElem?_drop,
      show off + d.length + (p - (off + d.length)) = p by omega, List.getElem?_append_left hp]

/-- A write's own bytes. -/
theorem write_in (off : Nat) (d b : Bytes) (p : Nat) (hb : off ≤ b.length) (h1 : off ≤ p)
    (h2 : p < off + d.length) : ((FOp.write off d).apply b)[p]? = d[p - off]? := by
  simp only [FOp.apply, show off - b.length = 0 by omega, List.replicate_zero, List.append_nil]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
    List.length_take, Nat.min_eq_left hb]

theorem trunc_get (n : Nat) (b : Bytes) (p : Nat) (hp : p < n) : ((FOp.trunc n).apply b)[p]? = b[p]? := by
  simp only [FOp.apply]; exact List.getElem?_take_of_lt hp

theorem apply_covers {cs : List Nat} {b : Bytes} (h : Covers cs b) {o : FOp} (ho : Outside cs.length o) :
    Covers cs (o.apply b) := by
  have h8 := covers_len8 h
  have hlen : ∀ p, p < 8 * cs.length → 16 + p < b.length := by
    intro p hp
    rcases covers_len h with h' | h'
    · omega
    · subst h'; simp at hp
  cases o with
  | write off d =>
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [write_get off d b p (by omega) (by simp only [Outside] at ho; omega)]; exact h.1 p hp
    · rw [write_get off d b (16 + p) (hlen p hp) (by simp only [Outside] at ho; omega)]; exact h.2 p hp
  | trunc n =>
    simp only [Outside] at ho
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [trunc_get n b p (by omega)]; exact h.1 p hp
    · rw [trunc_get n b (16 + p) (by omega)]; exact h.2 p hp

theorem outside_take {k off j : Nat} {d : Bytes} (h : Outside k (.write off d)) :
    Outside k (.write off (d.take j)) := by
  simp only [Outside, List.length_take] at h ⊢; omega

/-- **What a crash leaves keeps the cells.** -/
theorem persist_covers {cs : List Nat} {b x : Bytes} {ops : List FOp} (h : Covers cs b)
    (ho : ∀ o ∈ ops, Outside cs.length o) (hp : Persist b ops x) : Covers cs x := by
  refine persist_prefix h (fun k _ y hy o hget => ?_) hp
  have hm : o ∈ ops := List.mem_of_getElem? hget
  refine ⟨apply_covers hy (ho o hm), fun off d j e _ => ?_⟩
  subst e
  exact apply_covers hy (outside_take (ho _ hm))

theorem covers_mono {cs cs2 : List Nat} {b : Bytes} (h : Covers (cs ++ cs2) b) : Covers cs b := by
  refine ⟨h.1, fun p hp => ?_⟩
  have := h.2 p (by simp; omega)
  rw [this]
  simp only [bodyT, List.flatMap_append]
  rw [List.getElem?_append_left]
  rw [← bodyT, bodyT_length]; exact hp

theorem outside_mono {k k2 : Nat} {o : FOp} (hk : k ≤ k2) (h : Outside k2 o) : Outside k o := by
  cases o <;> simp only [Outside] at h ⊢ <;> omega

/-- **Appending the new cells** to a file that is exactly the old table. -/
theorem append_covers {cs cs2 : List Nat} {b : Bytes} (h : Covers cs b) (hl : b.length = 16 + 8 * cs.length) :
    Covers (cs ++ cs2) ((FOp.write b.length (bodyT cs2)).apply b) ∧
      ((FOp.write b.length (bodyT cs2)).apply b).length = 16 + 8 * (cs ++ cs2).length := by
  rw [write_end]
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, by simp [bodyT_length]; omega⟩
  · rw [List.getElem?_append_left (by omega)]; exact h.1 p hp
  · simp only [bodyT, List.flatMap_append]
    rw [← bodyT, ← bodyT]
    rcases Nat.lt_or_ge p (8 * cs.length) with hp' | hp'
    · rw [List.getElem?_append_left (by omega), h.2 p hp', List.getElem?_append_left (by rw [bodyT_length]; exact hp')]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by rw [bodyT_length]; exact hp'),
        bodyT_length, hl, show 16 + p - (16 + 8 * cs.length) = p - 8 * cs.length by omega]

/-- **Recovery**: truncate to the cells, write the count: the table of `cs`. -/
theorem recover_eq {cs : List Nat} {b : Bytes} (h : Covers cs b) (hl : 16 + 8 * cs.length ≤ b.length) :
    (FOp.write 8 (u64s cs.length)).apply ((FOp.trunc (16 + 8 * cs.length)).apply b) = (encT cs).toList := by
  have ht : ((FOp.trunc (16 + 8 * cs.length)).apply b).length = 16 + 8 * cs.length := by
    simp [FOp.apply]; omega
  unfold encT hdrT
  rw [Mochi.Impl.BA.toList_toByteArray]
  apply List.ext_getElem?
  intro p
  rcases Nat.lt_or_ge p 8 with h1 | h1
  · rw [write_get _ _ _ p (by omega) (Or.inl h1), trunc_get _ _ p (by omega), h.1 p h1,
      List.append_assoc, List.getElem?_append_left (by rw [u64s_length]; exact h1)]
  rcases Nat.lt_or_ge p 16 with h2 | h2
  · rw [write_in 8 _ _ p (by rw [ht]; omega) h1 (by rw [u64s_length]; omega), List.append_assoc,
      List.getElem?_append_right (by rw [u64s_length]; omega), u64s_length,
      List.getElem?_append_left (by rw [u64s_length]; omega)]
  have hw : ((FOp.write 8 (u64s cs.length)).apply ((FOp.trunc (16 + 8 * cs.length)).apply b)).length =
      16 + 8 * cs.length := by
    simp only [FOp.apply, List.length_append, List.length_take, List.length_drop, List.length_replicate,
      u64s_length] at ht ⊢
    omega
  have hr : (u64s tabMagic ++ u64s cs.length ++ bodyT cs).length = 16 + 8 * cs.length := by
    simp [u64s_length, bodyT_length]; omega
  rcases Nat.lt_or_ge p (16 + 8 * cs.length) with h3 | h3
  · rw [write_get _ _ _ p (by rw [ht]; exact h3) (Or.inr (by rw [u64s_length]; omega)),
      trunc_get _ _ p h3, show p = 16 + (p - 16) by omega, h.2 (p - 16) (by omega),
      List.getElem?_append_right (by simp [u64s_length])]
    simp [u64s_length]
  · rw [List.getElem?_eq_none (by rw [hw]; exact h3), List.getElem?_eq_none (by rw [hr]; exact h3)]

/-! ## With the length -/

/-- `Covers` and at least as long as the header and cells. -/
def CoversL (cs : List Nat) (b : Bytes) : Prop := Covers cs b ∧ 16 + 8 * cs.length ≤ b.length

theorem write_len (off : Nat) (d b : Bytes) : b.length ≤ ((FOp.write off d).apply b).length := by
  simp only [FOp.apply, List.length_append, List.length_take, List.length_drop, List.length_replicate]
  omega

theorem apply_coversL {cs : List Nat} {b : Bytes} (h : CoversL cs b) {o : FOp} (ho : Outside cs.length o) :
    CoversL cs (o.apply b) := by
  refine ⟨apply_covers h.1 ho, ?_⟩
  cases o with
  | write off d => exact Nat.le_trans h.2 (write_len off d b)
  | trunc n => simp only [Outside] at ho; simp only [FOp.apply, List.length_take]; have := h.2; omega

theorem persist_coversL {cs : List Nat} {b x : Bytes} {ops : List FOp} (h : CoversL cs b)
    (ho : ∀ o ∈ ops, Outside cs.length o) (hp : Persist b ops x) : CoversL cs x := by
  refine persist_prefix h (fun k _ y hy o hget => ?_) hp
  have hm : o ∈ ops := List.mem_of_getElem? hget
  refine ⟨apply_coversL hy (ho o hm), fun off d j e _ => ?_⟩
  subst e
  exact apply_coversL hy (outside_take (ho _ hm))

/-! ## In the file-system model -/

/-- `f` names inode `i` and no other name does. -/
def NoAlias (f : Name) (i : Ino) (D : Dir) : Prop := D f = some i ∧ ∀ g, g ≠ f → D g ≠ some i

/-- A directory operation that leaves `f` and `i` alone. -/
def DOk (f : Name) (i : Ino) : DOp → Prop
  | .create n j => n ≠ f ∧ j ≠ i
  | .rename a b => a ≠ f ∧ b ≠ f
  | .unlink n => n ≠ f

theorem dop_noAlias {f : Name} {i : Ino} {D : Dir} (h : NoAlias f i D) {o : DOp} (ho : DOk f i o) :
    NoAlias f i (o.apply D) := by
  obtain ⟨h1, h2⟩ := h
  cases o with
  | create n j =>
    obtain ⟨hn, hj⟩ := ho
    refine ⟨?_, fun g hg => ?_⟩
    · simp only [DOp.apply]; rw [if_neg (Ne.symm hn)]; exact h1
    · simp only [DOp.apply]; split
      · simpa using hj
      · exact h2 g hg
  | rename a b =>
    obtain ⟨ha, hb⟩ := ho
    simp only [DOp.apply]
    split
    · exact ⟨h1, h2⟩
    · rename_i j hj
      have hji : j ≠ i := fun e => h2 a ha (e ▸ hj)
      refine ⟨?_, fun g hg => ?_⟩
      · dsimp only; rw [if_neg (Ne.symm hb), if_neg (Ne.symm ha)]; exact h1
      · dsimp only; split
        · simpa using hji
        · split
          · simp
          · exact h2 g hg
  | unlink n =>
    refine ⟨?_, fun g hg => ?_⟩
    · simp only [DOp.apply]; rw [if_neg (Ne.symm ho)]; exact h1
    · simp only [DOp.apply]; split
      · simp
      · exact h2 g hg

theorem dops_noAlias {f : Name} {i : Ino} : ∀ {ops : List DOp} {D : Dir}, NoAlias f i D →
    (∀ o ∈ ops, DOk f i o) → NoAlias f i (applyDOps ops D)
  | [], _, h, _ => h
  | o :: ops, D, h, ho => by
    show NoAlias f i (applyDOps ops (o.apply D))
    exact dops_noAlias (dop_noAlias h (ho o (by simp))) (fun o' h' => ho o' (by simp [h']))

/-- **The table invariant**: the store directory exists durably; `f` names
inode `i` (and no other name does), in the cache and durably, and nothing
pending in the directory touches it; `i`'s durable and cached bytes cover `cs`;
its pending operations touch only the count or past the cells. -/
def TabInv (f : Name) (cs : List Nat) (fs : FS) : Prop :=
  fs.rdur = true ∧ ∃ i, i < fs.next ∧ NoAlias f i fs.dcache ∧ NoAlias f i fs.ddur ∧
    (∀ o ∈ fs.dpend, DOk f i o) ∧ CoversL cs (fs.files i).dur ∧ CoversL cs (fs.files i).cache ∧
    ∀ o ∈ (fs.files i).pend, Outside cs.length o

/-- The calls the writer and recovery make, and any call on other names. -/
def Allowed (f : Name) (k : Nat) : Call → Prop
  | .write g off d => g = f → Outside k (.write off d)
  | .trunc g n => g = f → 16 + 8 * k ≤ n
  | .rename a b => a ≠ f ∧ b ≠ f
  | .unlink g => g ≠ f
  | _ => True

theorem tabInv_setFile {f : Name} {cs : List Nat} {fs : FS} {i j : Ino} {F : File} (hij : j ≠ i)
    (h : fs.rdur = true ∧ i < fs.next ∧ NoAlias f i fs.dcache ∧ NoAlias f i fs.ddur ∧
      (∀ o ∈ fs.dpend, DOk f i o) ∧ CoversL cs (fs.files i).dur ∧ CoversL cs (fs.files i).cache ∧
      ∀ o ∈ (fs.files i).pend, Outside cs.length o) : TabInv f cs (fs.setFile j F) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : (fs.setFile j F).files i = fs.files i := by rw [setFile_files, if_neg (Ne.symm hij)]
  exact ⟨h0, i, h1, h2, h3, h4, by rw [e]; exact h5, by rw [e]; exact h6, by rw [e]; exact h7⟩

/-- The name `g` of inode `i` is `f`. -/
theorem name_eq {f g : Name} {i j : Ino} {D : Dir} (h : NoAlias f i D) (hg : D g = some j) (hj : j = i) :
    g = f := by
  subst hj
  rcases Classical.em (g = f) with e | e
  · exact e
  · exact absurd hg (h.2 g e)

/-- **Every allowed call keeps the table invariant.** -/
theorem tabInv_step {f : Name} {cs : List Nat} {fs fs' : FS} {c : Call} {r : Ret}
    (hinv : TabInv f cs fs) (hc : Allowed f cs.length c) (hs : Crash.Step fs c r fs') : TabInv f cs fs' := by
  obtain ⟨h0, i, h1, h2, h3, h4, h5, h6, h7⟩ := hinv
  have H : TabInv f cs fs := ⟨h0, i, h1, h2, h3, h4, h5, h6, h7⟩
  cases hs with
  | read _ => exact H
  | eexist _ => exact H
  | enoent _ _ => exact H
  | fail _ _ => exact H
  | mkdirExists _ => exact H
  | mkdir _ => exact ⟨h0, i, h1, h2, h3, h4, h5, h6, h7⟩
  | fsyncparent => exact ⟨by simp [h0], i, h1, h2, h3, h4, h5, h6, h7⟩
  | fsyncparentFail => exact ⟨by simp [h0], i, h1, h2, h3, h4, h5, h6, h7⟩
  | @create g hg =>
    have hgf : g ≠ f := fun e => by rw [e, h2.1] at hg; cases hg
    have hok : DOk f i (.create g fs.next) := ⟨hgf, Nat.ne_of_gt h1⟩
    have e : (fun j => if j = fs.next then File.empty else fs.files j) i = fs.files i := by
      simp only [if_neg (Nat.ne_of_lt h1)]
    refine ⟨h0, i, Nat.lt_succ_of_lt h1, dop_noAlias h2 hok, h3, ?_, ?_, ?_, ?_⟩
    · intro o ho; rcases List.mem_append.1 ho with ho | ho
      · exact h4 o ho
      · simp at ho; subst ho; exact hok
    · simp only [e]; exact h5
    · simp only [e]; exact h6
    · simp only [e]; exact h7
  | @rename a b _ _ =>
    have hok : DOk f i (.rename a b) := hc
    refine ⟨h0, i, h1, dop_noAlias h2 hok, h3, ?_, h5, h6, h7⟩
    intro o ho; rcases List.mem_append.1 ho with ho | ho
    · exact h4 o ho
    · simp at ho; subst ho; exact hok
  | @unlink g _ =>
    have hok : DOk f i (.unlink g) := hc
    refine ⟨h0, i, h1, dop_noAlias h2 hok, h3, ?_, h5, h6, h7⟩
    intro o ho; rcases List.mem_append.1 ho with ho | ho
    · exact h4 o ho
    · simp at ho; subst ho; exact hok
  | fsyncdir =>
    exact ⟨h0, i, h1, h2, dops_noAlias h3 h4, by simp, h5, h6, h7⟩
  | @fsyncdirFail k _ =>
    exact ⟨h0, i, h1, h2, dops_noAlias h3 (fun o ho => h4 o (List.mem_of_mem_take ho)), by simp, h5, h6, h7⟩
  | @write g j off d n hg hn =>
    rcases Classical.em (j = i) with e | e
    · have hgf := name_eq h2 hg e
      subst e
      have ho : Outside cs.length (.write off (d.take n)) := outside_take (hc hgf)
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> simp only [setFile_files, if_pos rfl]
      · exact h5
      · exact apply_coversL h6 ho
      · intro o hm; rcases List.mem_append.1 hm with hm | hm
        · exact h7 o hm
        · simp at hm; subst hm; exact ho
    · exact tabInv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  | @append g j d n hg hn =>
    rcases Classical.em (j = i) with e | e
    · subst e
      have ho : Outside cs.length (.write (fs.files j).cache.length (d.take n)) := Or.inr h6.2
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> simp only [setFile_files, if_pos rfl]
      · exact h5
      · exact apply_coversL h6 ho
      · intro o hm; rcases List.mem_append.1 hm with hm | hm
        · exact h7 o hm
        · simp at hm; subst hm; exact ho
    · exact tabInv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  | @trunc g j n hg =>
    rcases Classical.em (j = i) with e | e
    · have hgf := name_eq h2 hg e
      subst e
      have ho : Outside cs.length (.trunc n) := hc hgf
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> simp only [setFile_files, if_pos rfl]
      · exact h5
      · exact apply_coversL h6 ho
      · intro o hm; rcases List.mem_append.1 hm with hm | hm
        · exact h7 o hm
        · simp at hm; subst hm; exact ho
    · exact tabInv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  | @fsync g j hg =>
    rcases Classical.em (j = i) with e | e
    · subst e
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> simp only [setFile_files, if_pos rfl]
      · exact persist_coversL h5 h7 (persist_full _ _)
      · exact h6
      · simp
    · exact tabInv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  | @fsyncFail g j b hg hp =>
    rcases Classical.em (j = i) with e | e
    · subst e
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> simp only [setFile_files, if_pos rfl]
      · exact persist_coversL h5 h7 hp
      · exact h6
      · simp
    · exact tabInv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- **Any crash keeps the table invariant.** -/
theorem tabInv_crash {f : Name} {cs : List Nat} {fs fs' : FS} (hinv : TabInv f cs fs) (hc : Crash fs fs') :
    TabInv f cs fs' := by
  rcases hc with e | hp
  · subst e; exact hinv
  obtain ⟨h0, i, h1, h2, h3, h4, h5, h6, h7⟩ := hinv
  obtain ⟨hr, -, -, hdc, hdp, hnx, -, hdur⟩ := hp
  have hr' : fs'.rdur = true := by rcases hr with e | e <;> rw [e] <;> simp [h0]
  obtain ⟨⟨k, -, hdd⟩, hf⟩ := hdur hr'
  obtain ⟨hp1, hp2, hp3⟩ := hf i
  have hna : NoAlias f i fs'.ddur := by
    rw [hdd]; exact dops_noAlias h3 (fun o ho => h4 o (List.mem_of_mem_take ho))
  have hcov := persist_coversL h5 h7 hp1
  exact ⟨hr', i, by rw [hnx]; exact h1, by rw [hdc]; exact hna, hna, by rw [hdp]; simp, hcov,
    by rw [hp2]; exact hcov, by rw [hp3]; simp⟩

/-- **Growing the table**: on a coherent, exact file (its cache is its durable
bytes with the pending operations applied, and is exactly the header and the
cells), appending the new cells in full and an `fsync` that returns `ok` give
the invariant for the grown cells. -/
theorem tabInv_grow {f : Name} {cs cs2 : List Nat} {fs fs1 fs2 : FS} {r1 : Ret}
    (hinv : TabInv f cs fs)
    (hco : ∀ i, fs.dcache f = some i → (fs.files i).cache = applyOps (fs.files i).pend (fs.files i).dur ∧
      (fs.files i).cache.length = 16 + 8 * cs.length)
    (h1 : Crash.Step fs (.append f (bodyT cs2)) r1 fs1) (hr1 : r1 = .wrote (bodyT cs2).length)
    (h2 : Crash.Step fs1 (.fsync f) .ok fs2) : TabInv f (cs ++ cs2) fs2 := by
  obtain ⟨g0, i, g1, g2, g3, g4, g5, g6, g7⟩ := hinv
  obtain ⟨hc1, hc2⟩ := hco i g2.1
  rcases step_append h1 with ⟨-, e | e⟩ | ⟨j, n, hj, hn, hr, rfl⟩
  · rw [hr1] at e; cases e
  · rw [hr1] at e; cases e
  rw [g2.1] at hj; cases hj
  have hnf : n = (bodyT cs2).length := by
    rw [hr1] at hr; unfold writeRet at hr; split at hr
    · cases hr; assumption
    · cases hr
  subst hnf
  rw [List.take_length] at *
  cases h2 with
  | @fsync g k hk =>
    have hki : k = i := by
      have hk' : fs.dcache f = some k := hk
      rw [g2.1] at hk'; cases hk'; rfl
    subst hki
    have hgrow := append_covers g6.1 hc2 (cs2 := cs2)
    have hdur : applyOps ((fs.files k).pend ++ [.write (fs.files k).cache.length (bodyT cs2)]) (fs.files k).dur =
        (FOp.write (fs.files k).cache.length (bodyT cs2)).apply (fs.files k).cache := by
      rw [applyOps_snoc, ← hc1]
    have hL : CoversL (cs ++ cs2) ((FOp.write (fs.files k).cache.length (bodyT cs2)).apply (fs.files k).cache) :=
      ⟨hgrow.1, by rw [hgrow.2]; exact Nat.le_refl _⟩
    refine ⟨g0, k, g1, g2, g3, g4, ?_, ?_, ?_⟩ <;> simp only [FS.setFile, ↓reduceIte]
    · rw [hdur]; exact hL
    · exact hL
    · simp

/-! ## The body as a prefix of the right cells (no count needed)

`ckpt_atomic` lets a crash leave any stamp written since `init`, so a stamp's
count may name more cells than a recovery since then kept. The invariant below
needs no count: every byte the table file holds past its header is the right
byte of `bodyT full` at that place, so recovery keeps the whole cells present
and extends from the log. -/

/-- `b` has the header's magic, at least the header, and past it a prefix of `Bd`. -/
def GoodB (mg : Nat) (Bd : List UInt8) (b : Bytes) : Prop :=
  16 ≤ b.length ∧ (∀ p, p < 8 → b[p]? = (u64s mg)[p]?) ∧ ∀ p, 16 + p < b.length → b[16 + p]? = Bd[p]?

/-- An operation writing only the count bytes, or the right bytes of `Bd`, or truncating past the header. -/
def GoodOp (mg : Nat) (Bd : List UInt8) : FOp → Prop
  | .write off d => (off = 0 ∧ d.length ≤ 16 ∧ ∀ q, q < 8 → q < d.length → d[q]? = (u64s mg)[q]?) ∨
      (8 ≤ off ∧ off + d.length ≤ 16) ∨ (16 ≤ off ∧ ∀ q, q < d.length → d[q]? = Bd[off - 16 + q]?)
  | .trunc n => 16 ≤ n

variable {mg : Nat}

/-- No zero-filled gap: a body write starts within the bytes it is applied to. -/
def OffOk : FOp → Bytes → Prop
  | .write off d, b => off ≤ b.length ∨ off + d.length ≤ 16
  | .trunc _, _ => True

/-- Each operation in turn starts within the bytes before it. -/
def Chain : Bytes → List FOp → Prop
  | _, [] => True
  | b, o :: os => OffOk o b ∧ Chain (o.apply b) os

theorem goodOp_take {Bd : List UInt8} {off j : Nat} {d : Bytes} (h : GoodOp mg Bd (.write off d)) :
    GoodOp mg Bd (.write off (d.take j)) := by
  simp only [GoodOp, List.length_take] at h ⊢
  rcases h with ⟨h0, h1, h2⟩ | h | ⟨h1, h2⟩
  · left; refine ⟨h0, by omega, fun q hq hq2 => ?_⟩
    rw [List.getElem?_take_of_lt (by omega)]; exact h2 q hq (by omega)
  · right; left; omega
  · right; right; refine ⟨h1, fun q hq => ?_⟩
    rw [List.getElem?_take_of_lt (by omega)]; exact h2 q (by omega)

theorem offOk_take {off j : Nat} {d b : Bytes} (h : OffOk (.write off d) b) : OffOk (.write off (d.take j)) b := by
  simp only [OffOk, List.length_take] at h ⊢; omega

theorem apply_good {Bd : List UInt8} {b : Bytes} (h : GoodB mg Bd b) {o : FOp} (ho : GoodOp mg Bd o) (hk : OffOk o b) :
    GoodB mg Bd (o.apply b) := by
  obtain ⟨h0, h1, h2⟩ := h
  cases o with
  | trunc n =>
    simp only [GoodOp] at ho
    refine ⟨by simp [FOp.apply]; omega, fun p hp => ?_, fun p hp => ?_⟩
    · rw [trunc_get n b p (by omega)]; exact h1 p hp
    · have : 16 + p < n := by simp [FOp.apply] at hp; omega
      rw [trunc_get n b _ this]; exact h2 p (by simp [FOp.apply] at hp; omega)
  | write off d =>
    have hl := write_len off d b
    simp only [GoodOp] at ho
    simp only [OffOk] at hk
    rcases ho with ⟨ha, hd, hm⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst ha
      refine ⟨by omega, fun p hp => ?_, fun p hp => ?_⟩
      · rcases Nat.lt_or_ge p d.length with c | c
        · rw [write_in 0 d b p (Nat.zero_le _) (Nat.zero_le _) (by omega), hm (p - 0) (by omega) (by omega),
            Nat.sub_zero]
        · rw [write_get 0 d b p (by omega) (Or.inr (by omega))]; exact h1 p hp
      · have hlen : ((FOp.write 0 d).apply b).length = b.length := by
          simp only [FOp.apply, List.length_append, List.length_take, List.length_drop, List.length_replicate]
          omega
        rw [write_get 0 d b (16 + p) (by omega) (Or.inr (by omega))]; exact h2 p (by omega)
    · refine ⟨by omega, fun p hp => ?_, fun p hp => ?_⟩
      · rw [write_get off d b p (by omega) (Or.inl (by omega))]; exact h1 p hp
      · have hlen : ((FOp.write off d).apply b).length = b.length := by
          simp only [FOp.apply, List.length_append, List.length_take, List.length_drop, List.length_replicate]
          omega
        rw [write_get off d b (16 + p) (by omega) (Or.inr (by omega))]; exact h2 p (by omega)
    · have hoff : off ≤ b.length := by omega
      refine ⟨by omega, fun p hp => ?_, fun p hp => ?_⟩
      · rw [write_get off d b p (by omega) (Or.inl (by omega))]; exact h1 p hp
      · rcases Nat.lt_or_ge (16 + p) off with c1 | c1
        · rw [write_get off d b (16 + p) (by omega) (Or.inl c1)]; exact h2 p (by omega)
        rcases Nat.lt_or_ge (16 + p) (off + d.length) with c2 | c2
        · rw [write_in off d b (16 + p) hoff c1 c2, hb (16 + p - off) (by omega)]
          congr 1; omega
        · have hlen : ((FOp.write off d).apply b).length = max b.length (off + d.length) := by
            simp only [FOp.apply, List.length_append, List.length_take, List.length_drop, List.length_replicate]
            omega
          rw [write_get off d b (16 + p) (by rw [hlen] at hp; omega) (Or.inr c2)]
          exact h2 p (by rw [hlen] at hp; omega)

theorem chain_good {Bd : List UInt8} : ∀ {b : Bytes} {ops : List FOp}, GoodB mg Bd b → (∀ o ∈ ops, GoodOp mg Bd o) →
    Chain b ops → ∀ k, k ≤ ops.length → GoodB mg Bd (applyOps (ops.take k) b) ∧
      ∀ off d j, ops[k]? = some (.write off d) → GoodB mg Bd ((FOp.write off (d.take j)).apply (applyOps (ops.take k) b))
  | b, [], hb, _, _, k, hk => by
    have : k = 0 := by simp at hk; omega
    subst this
    exact ⟨hb, fun _ _ _ h => by simp at h⟩
  | b, o :: os, hb, ho, hc, k, hk => by
    obtain ⟨hc1, hc2⟩ := hc
    rcases k with _ | k
    · refine ⟨hb, fun off d j h => ?_⟩
      simp at h; subst h
      exact apply_good hb (goodOp_take (ho _ (by simp))) (offOk_take hc1)
    · have := chain_good (apply_good hb (ho o (by simp)) hc1) (fun o' h' => ho o' (by simp [h'])) hc2 k
        (by simp at hk; omega)
      simpa [applyOps] using this

/-- **What a crash leaves of a good chain is good.** -/
theorem persist_good {Bd : List UInt8} {b x : Bytes} {ops : List FOp} (hb : GoodB mg Bd b)
    (ho : ∀ o ∈ ops, GoodOp mg Bd o) (hc : Chain b ops) (hp : Persist b ops x) : GoodB mg Bd x := by
  obtain ⟨k, hk, h | ⟨off, d, j, hget, -, hx⟩⟩ := hp
  · rw [h]; exact (chain_good hb ho hc k hk).1
  · rw [hx]; exact (chain_good hb ho hc k hk).2 off d j hget

theorem chain_snoc : ∀ (b : Bytes) (ops : List FOp) (o : FOp),
    Chain b (ops ++ [o]) ↔ Chain b ops ∧ OffOk o (applyOps ops b)
  | b, [], o => by simp [Chain, applyOps]
  | b, p :: ops, o => by
    simp only [List.cons_append, Chain]
    rw [chain_snoc (p.apply b) ops o]
    simp [applyOps, and_assoc]

/-- The right cells grow with the log: a good file stays good. -/
theorem good_mono {Bd Bd2 : List UInt8} {b : Bytes} (h : GoodB mg Bd b) : GoodB mg (Bd ++ Bd2) b := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, fun p hp => ?_⟩
  rw [h2 p hp]
  have hlt : p < Bd.length := by
    have := h2 p hp
    rcases Nat.lt_or_ge p Bd.length with c | c
    · exact c
    · rw [List.getElem?_eq_none c] at this
      exact absurd this (by rw [List.getElem?_eq_getElem hp]; simp)
  rw [List.getElem?_append_left hlt]

theorem goodOp_mono {Bd Bd2 : List UInt8} {o : FOp} (h : GoodOp mg Bd o) (hw : ∀ off d, o = .write off d → 16 ≤ off →
    off - 16 + d.length ≤ Bd.length) : GoodOp mg (Bd ++ Bd2) o := by
  cases o with
  | trunc n => exact h
  | write off d =>
    simp only [GoodOp] at h ⊢
    rcases h with h | h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right; refine ⟨h1, fun q hq => ?_⟩
      rw [h2 q hq, List.getElem?_append_left (by have := hw off d rfl h1; omega)]

/-- **Recovery from a good file**: keep `m` whole cells present (any `m` up to
those present, e.g. whole rows), truncate, write the header: exactly the table of
the first `m` cells. -/
theorem recover_good {full : List Nat} {b : Bytes} (h : GoodB mg (bodyT full) b) {m : Nat}
    (hm : m ≤ (b.length - 16) / 8) :
    m ≤ full.length ∧
      (FOp.write 0 (u64s mg ++ u64s m)).apply ((FOp.trunc (16 + 8 * m)).apply b) = (encTM mg (full.take m)).toList := by
  obtain ⟨h0, h1, h2⟩ := h
  have hlenB : b.length ≤ 16 + 8 * full.length := by
    rcases Nat.lt_or_ge b.length (16 + 8 * full.length + 1) with c | c
    · omega
    · have := h2 (8 * full.length) (by omega)
      have hz : (bodyT full)[8 * full.length]? = none :=
        List.getElem?_eq_none (by rw [bodyT_length]; exact Nat.le_refl _)
      rw [hz, List.getElem?_eq_getElem (by omega)] at this
      cases this
  have hmf : m ≤ full.length := by omega
  refine ⟨hmf, ?_⟩
  have hfl : (full.take m).length = m := by simp; omega
  have hpre : bodyT full = bodyT (full.take m) ++ bodyT (full.drop m) := by
    unfold bodyT; rw [← List.flatMap_append, List.take_append_drop]
  have hh : (u64s mg ++ u64s m).length = 16 := by simp [u64s_length]
  have ht : ((FOp.trunc (16 + 8 * m)).apply b).length = 16 + 8 * m := by simp [FOp.apply]; omega
  have hw : ∀ t : Bytes, 16 ≤ t.length → (FOp.write 0 (u64s mg ++ u64s m)).apply t =
      (u64s mg ++ u64s m) ++ t.drop 16 := by
    intro t ht16
    simp only [FOp.apply, Nat.zero_sub, List.replicate_zero, List.append_nil, List.take_zero, List.nil_append, hh]
  rw [hw _ (by omega)]
  unfold encTM
  rw [Mochi.Impl.BA.toList_toByteArray, hfl, List.append_assoc, List.append_assoc]
  congr 2
  apply List.ext_getElem?
  intro p
  rcases Nat.lt_or_ge p (8 * m) with c | c
  · rw [List.getElem?_drop, trunc_get _ _ _ (by omega), h2 p (by omega), hpre,
      List.getElem?_append_left (by rw [bodyT_length, hfl]; exact c)]
  · rw [List.getElem?_eq_none (by simp [FOp.apply]; omega), List.getElem?_eq_none (by rw [bodyT_length, hfl]; exact c)]

/-! ## The prefix invariant in the file-system model -/

/-- The cache is the durable bytes with the pending operations applied, each
starting within the bytes before it. -/
def Coherent (F : File) : Prop := F.cache = applyOps F.pend F.dur ∧ Chain F.dur F.pend

/-- **The prefix invariant**: as `TabInv`'s directory part; the durable and
cached bytes are good; the pending operations are good; and the file is
coherent, or (after a failed `fsync`) has nothing pending. -/
def PInv (mg : Nat) (f : Name) (Bd : List UInt8) (fs : FS) : Prop :=
  fs.rdur = true ∧ ∃ i, i < fs.next ∧ NoAlias f i fs.dcache ∧ NoAlias f i fs.ddur ∧
    (∀ o ∈ fs.dpend, DOk f i o) ∧ GoodB mg Bd (fs.files i).dur ∧ GoodB mg Bd (fs.files i).cache ∧
    (∀ o ∈ (fs.files i).pend, GoodOp mg Bd o) ∧ (Coherent (fs.files i) ∨ (fs.files i).pend = [])

/-- The writer's calls: on `f`, only on a coherent file and only good writes
(the count bytes, or the right bytes, starting within the file) and truncation
past the header; on other names, anything but renaming or unlinking `f`. -/
def AllowedP (mg : Nat) (f : Name) (Bd : List UInt8) (fs : FS) : Call → Prop
  | .write g off d => g = f → ∀ i, fs.dcache f = some i → Coherent (fs.files i) ∧
      GoodOp mg Bd (.write off d) ∧ OffOk (.write off d) (fs.files i).cache
  | .append g d => g = f → ∀ i, fs.dcache f = some i → Coherent (fs.files i) ∧
      GoodOp mg Bd (.write (fs.files i).cache.length d)
  | .trunc g n => g = f → ∀ i, fs.dcache f = some i → Coherent (fs.files i) ∧ 16 ≤ n
  | .rename a b => a ≠ f ∧ b ≠ f
  | .unlink g => g ≠ f
  | _ => True

theorem pinv_setFile {f : Name} {Bd : List UInt8} {fs : FS} {i j : Ino} {F : File} (hij : j ≠ i)
    (h : fs.rdur = true ∧ i < fs.next ∧ NoAlias f i fs.dcache ∧ NoAlias f i fs.ddur ∧
      (∀ o ∈ fs.dpend, DOk f i o) ∧ GoodB mg Bd (fs.files i).dur ∧ GoodB mg Bd (fs.files i).cache ∧
      (∀ o ∈ (fs.files i).pend, GoodOp mg Bd o) ∧ (Coherent (fs.files i) ∨ (fs.files i).pend = [])) :
    PInv mg f Bd (fs.setFile j F) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have e : (fs.setFile j F).files i = fs.files i := by rw [setFile_files, if_neg (Ne.symm hij)]
  exact ⟨h0, i, h1, h2, h3, h4, by rw [e]; exact h5, by rw [e]; exact h6, by rw [e]; exact h7, by rw [e]; exact h8⟩

/-- A good write added to a coherent file. -/
theorem coherent_snoc {Bd : List UInt8} {F : File} (hc : Coherent F) (hg : GoodB mg Bd F.cache) {o : FOp}
    (ho : GoodOp mg Bd o) (hk : OffOk o F.cache) :
    Coherent { F with cache := o.apply F.cache, pend := F.pend ++ [o] } ∧ GoodB mg Bd (o.apply F.cache) := by
  obtain ⟨c1, c2⟩ := hc
  refine ⟨⟨?_, ?_⟩, apply_good hg ho hk⟩
  · show o.apply F.cache = applyOps (F.pend ++ [o]) F.dur
    rw [applyOps_snoc, ← c1]
  · show Chain F.dur (F.pend ++ [o])
    rw [chain_snoc, ← c1]; exact ⟨c2, hk⟩

/-- **Every allowed call keeps the prefix invariant.** -/
theorem pinv_step {f : Name} {Bd : List UInt8} {fs fs' : FS} {c : Call} {r : Ret}
    (hinv : PInv mg f Bd fs) (hc : AllowedP mg f Bd fs c) (hs : Crash.Step fs c r fs') : PInv mg f Bd fs' := by
  obtain ⟨h0, i, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv
  have H : PInv mg f Bd fs := ⟨h0, i, h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases hs with
  | read _ => exact H
  | eexist _ => exact H
  | enoent _ _ => exact H
  | fail _ _ => exact H
  | mkdirExists _ => exact H
  | mkdir _ => exact ⟨h0, i, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | fsyncparent => exact ⟨by simp [h0], i, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | fsyncparentFail => exact ⟨by simp [h0], i, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | @create g hg =>
    have hgf : g ≠ f := fun e => by rw [e, h2.1] at hg; cases hg
    have hok : DOk f i (.create g fs.next) := ⟨hgf, Nat.ne_of_gt h1⟩
    have e : (fun j => if j = fs.next then File.empty else fs.files j) i = fs.files i := by
      simp only [if_neg (Nat.ne_of_lt h1)]
    refine ⟨h0, i, Nat.lt_succ_of_lt h1, dop_noAlias h2 hok, h3, ?_, ?_, ?_, ?_, ?_⟩
    · intro o ho; rcases List.mem_append.1 ho with ho | ho
      · exact h4 o ho
      · simp at ho; subst ho; exact hok
    · simp only [e]; exact h5
    · simp only [e]; exact h6
    · simp only [e]; exact h7
    · simp only [e]; exact h8
  | @rename a b _ _ =>
    have hok : DOk f i (.rename a b) := hc
    refine ⟨h0, i, h1, dop_noAlias h2 hok, h3, ?_, h5, h6, h7, h8⟩
    intro o ho; rcases List.mem_append.1 ho with ho | ho
    · exact h4 o ho
    · simp at ho; subst ho; exact hok
  | @unlink g _ =>
    have hok : DOk f i (.unlink g) := hc
    refine ⟨h0, i, h1, dop_noAlias h2 hok, h3, ?_, h5, h6, h7, h8⟩
    intro o ho; rcases List.mem_append.1 ho with ho | ho
    · exact h4 o ho
    · simp at ho; subst ho; exact hok
  | fsyncdir =>
    exact ⟨h0, i, h1, h2, dops_noAlias h3 h4, by simp, h5, h6, h7, h8⟩
  | @fsyncdirFail k _ =>
    exact ⟨h0, i, h1, h2, dops_noAlias h3 (fun o ho => h4 o (List.mem_of_mem_take ho)), by simp, h5, h6, h7, h8⟩
  | @write g j off d n hg hn =>
    rcases Classical.em (j = i) with e | e
    · have hgf := name_eq h2 hg e
      subst e
      obtain ⟨hco, hgo, hko⟩ := hc hgf j (hgf ▸ hg)
      have ⟨hc', hg'⟩ := coherent_snoc hco h6 (goodOp_take (j := n) hgo) (offOk_take hko)
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [FS.setFile, ↓reduceIte]
      · exact h5
      · exact hg'
      · intro o hm; rcases List.mem_append.1 hm with hm | hm
        · exact h7 o hm
        · simp at hm; subst hm; exact goodOp_take hgo
      · exact Or.inl hc'
    · exact pinv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | @append g j d n hg hn =>
    rcases Classical.em (j = i) with e | e
    · have hgf := name_eq h2 hg e
      subst e
      obtain ⟨hco, hgo⟩ := hc hgf j (hgf ▸ hg)
      have hko : OffOk (.write (fs.files j).cache.length (d.take n)) (fs.files j).cache := Or.inl (Nat.le_refl _)
      have ⟨hc', hg'⟩ := coherent_snoc hco h6 (goodOp_take (j := n) hgo) hko
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [FS.setFile, ↓reduceIte]
      · exact h5
      · exact hg'
      · intro o hm; rcases List.mem_append.1 hm with hm | hm
        · exact h7 o hm
        · simp at hm; subst hm; exact goodOp_take hgo
      · exact Or.inl hc'
    · exact pinv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | @trunc g j n hg =>
    rcases Classical.em (j = i) with e | e
    · have hgf := name_eq h2 hg e
      subst e
      obtain ⟨hco, hn⟩ := hc hgf j (hgf ▸ hg)
      have ⟨hc', hg'⟩ := coherent_snoc (o := .trunc n) hco h6 hn trivial
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [FS.setFile, ↓reduceIte]
      · exact h5
      · exact hg'
      · intro o hm; rcases List.mem_append.1 hm with hm | hm
        · exact h7 o hm
        · simp at hm; subst hm; exact hn
      · exact Or.inl hc'
    · exact pinv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | @fsync g j hg =>
    rcases Classical.em (j = i) with e | e
    · subst e
      have hd : GoodB mg Bd (applyOps (fs.files j).pend (fs.files j).dur) := by
        rcases h8 with ⟨c1, c2⟩ | c
        · rw [← c1]; exact h6
        · rw [c]; exact h5
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [FS.setFile, ↓reduceIte]
      · exact hd
      · exact h6
      · simp
      · exact Or.inr trivial
    · exact pinv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | @fsyncFail g j b hg hp =>
    rcases Classical.em (j = i) with e | e
    · subst e
      have hd : GoodB mg Bd b := by
        rcases h8 with ⟨c1, c2⟩ | c
        · exact persist_good h5 h7 c2 hp
        · rw [c] at hp; rw [persist_nil.1 hp]; exact h5
      refine ⟨h0, j, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩ <;> simp only [FS.setFile, ↓reduceIte]
      · exact hd
      · exact h6
      · simp
      · exact Or.inr trivial
    · exact pinv_setFile e ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Any crash keeps the prefix invariant**, and leaves the file coherent. -/
theorem pinv_crash {f : Name} {Bd : List UInt8} {fs fs' : FS} (hinv : PInv mg f Bd fs) (hc : Crash fs fs') :
    PInv mg f Bd fs' := by
  rcases hc with e | hp
  · subst e; exact hinv
  obtain ⟨h0, i, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv
  obtain ⟨hr, -, -, hdc, hdp, hnx, -, hdur⟩ := hp
  have hr' : fs'.rdur = true := by rcases hr with e | e <;> rw [e] <;> simp [h0]
  obtain ⟨⟨k, -, hdd⟩, hf⟩ := hdur hr'
  obtain ⟨hp1, hp2, hp3⟩ := hf i
  have hna : NoAlias f i fs'.ddur := by
    rw [hdd]; exact dops_noAlias h3 (fun o ho => h4 o (List.mem_of_mem_take ho))
  have hg : GoodB mg Bd (fs'.files i).dur := by
    rcases h8 with ⟨c1, c2⟩ | c
    · exact persist_good h5 h7 c2 hp1
    · rw [c] at hp1; rw [persist_nil.1 hp1]; exact h5
  exact ⟨hr', i, by rw [hnx]; exact h1, by rw [hdc]; exact hna, hna, by rw [hdp]; simp, hg,
    by rw [hp2]; exact hg, by rw [hp3]; simp, Or.inl ⟨by rw [hp2, hp3]; rfl, by rw [hp3]; trivial⟩⟩

/-- **After any run and crash, recovery gives a prefix of the right table**: from
the file's bytes, keeping whole cells present, truncating and writing
the count gives `encT (full.take n)` for the `n` whole cells present (then the
writer appends `full.drop n`, the extension proved equal to the rebuild). -/
theorem pinv_recover {f : Name} {full : List Nat} {fs : FS} (hinv : PInv mg f (bodyT full) fs) :
    ∃ i, fs.dcache f = some i ∧ ∀ m, m ≤ ((fs.files i).cache.length - 16) / 8 → m ≤ full.length ∧
      (FOp.write 0 (u64s mg ++ u64s m)).apply ((FOp.trunc (16 + 8 * m)).apply (fs.files i).cache) =
        (encTM mg (full.take m)).toList := by
  obtain ⟨-, i, -, h2, -, -, -, h6, -, -⟩ := hinv
  exact ⟨i, h2.1, fun m hm => recover_good h6 hm⟩

end Mochi.Disk
