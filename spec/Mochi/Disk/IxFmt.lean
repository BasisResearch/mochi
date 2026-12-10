import Mochi.Disk.Mmap
import Mochi.Disk.IxFile

/-!
# C27 S1: the change index as a fixed-width file, read in place

A table file is a 16-byte header (the magic, then the number of cells, each a
little-endian u64) followed by its cells, 8 bytes each. Cell `c` is at byte
`16 + 8c`, so a read is arithmetic and one 8-byte load: nothing is parsed.

The change index (`ixOf`, `ChangeIx`) is the table of its entries flattened,
three cells per change: id, payload offset in `.mochi/objects`, payload length.

* `rdU64_cell`: in an encoded table, cell `c` reads back as written.
* `encT_append`: the table of `cs ++ cs2` is the table of `cs` with the cells of
  `cs2` appended and the count rewritten, which is how a landing extends it.
* `changeAtM_eq`: reading a change through the mapped index file and the mapped
  objects file is `changeAt` (so, by `changeAt_eq`, the loaded state's change),
  when the mappings' bytes are the objects file and the encoded index.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Codec

/-- The table magic, "MOCHIXT1" read little-endian. -/
def tabMagic : Nat := 0x315458494843 * 256 * 256 + 0x4f4d

def u64s (n : Nat) : List UInt8 := digits 8 n

/-- The cells as bytes. -/
def bodyT (cs : List Nat) : List UInt8 := cs.flatMap u64s

/-- The header for `n` cells. -/
def hdrT (n : Nat) : List UInt8 := u64s tabMagic ++ u64s n

/-- **A table file.** -/
def encT (cs : List Nat) : ByteArray := (hdrT cs.length ++ bodyT cs).toByteArray

/-- Every cell fits in a u64. -/
def Fits (cs : List Nat) : Prop := ∀ c ∈ cs, c < 256 ^ 8

theorem u64s_length (n : Nat) : (u64s n).length = 8 := digits_length 8 n

theorem bodyT_length : ∀ cs : List Nat, (bodyT cs).length = 8 * cs.length
  | [] => rfl
  | c :: cs => by
    simp only [bodyT, List.flatMap_cons, List.length_append, u64s_length, List.length_cons] at *
    have := bodyT_length cs; unfold bodyT at this; rw [this]; omega

theorem bodyT_drop : ∀ (cs : List Nat) (c : Nat), (bodyT cs).drop (8 * c) = bodyT (cs.drop c)
  | [], c => by simp [bodyT]
  | x :: cs, 0 => by simp
  | x :: cs, c + 1 => by
    have := bodyT_drop cs c
    simp only [bodyT, List.flatMap_cons, List.drop_succ_cons] at *
    rw [show 8 * (c + 1) = (u64s x).length + 8 * c by rw [u64s_length]; omega,
      ← List.drop_drop, List.drop_left, this]

theorem rdU64_of {B : ByteArray} {pre post : List UInt8} {v : Nat}
    (h : B.toList = pre ++ u64s v ++ post) : rdU64 B pre.length = v % 256 ^ 8 := by
  have hs : pre.length + 8 ≤ B.size := by
    have := congrArg List.length h
    have e : B.size = B.toList.length := by simp [BA.toList_eq]
    simp only [List.length_append, u64s_length] at this
    omega
  unfold rdU64
  rw [if_pos hs, BA.toList_extract, h, List.append_assoc, List.drop_left,
    show pre.length + 8 - pre.length = 8 by omega, List.take_left' (u64s_length v)]
  exact leNat_digits 8 v

/-- **Cell `c` of a table reads back as written.** -/
theorem rdU64_cell {cs : List Nat} (hf : Fits cs) {c : Nat} (hc : c < cs.length) :
    rdU64 (encT cs) (16 + 8 * c) = cs[c] := by
  have hd := bodyT_drop cs c
  have e : bodyT cs = (bodyT cs).take (8 * c) ++ (u64s cs[c] ++ bodyT (cs.drop (c + 1))) := by
    conv => lhs; rw [← List.take_append_drop (8 * c) (bodyT cs)]
    rw [hd, List.drop_eq_getElem_cons hc]
    rfl
  have hl : (hdrT cs.length ++ (bodyT cs).take (8 * c)).length = 16 + 8 * c := by
    simp [hdrT, u64s_length, bodyT_length]; omega
  have h : (encT cs).toList = (hdrT cs.length ++ (bodyT cs).take (8 * c)) ++ u64s cs[c] ++
      bodyT (cs.drop (c + 1)) := by
    unfold encT
    rw [BA.toList_toByteArray]
    conv => lhs; rw [e]
    simp only [List.append_assoc]
  rw [← hl, rdU64_of h]
  exact Nat.mod_eq_of_lt (hf _ (List.getElem_mem hc))

theorem rdU64_count {cs : List Nat} (hn : cs.length < 256 ^ 8) : rdU64 (encT cs) 8 = cs.length := by
  have h : (encT cs).toList = u64s tabMagic ++ u64s cs.length ++ bodyT cs := by
    unfold encT hdrT; rw [BA.toList_toByteArray]
  have := rdU64_of (pre := u64s tabMagic) h
  rw [u64s_length] at this
  rw [this, Nat.mod_eq_of_lt hn]

/-- **Appending cells**: the new table is the old one's cells with the new cells
appended, under a header with the new count. -/
theorem encT_append (cs cs2 : List Nat) :
    (encT (cs ++ cs2)).toList = hdrT (cs ++ cs2).length ++ ((encT cs).toList.drop 16 ++ bodyT cs2) := by
  unfold encT
  rw [BA.toList_toByteArray, BA.toList_toByteArray]
  have : (hdrT cs.length).length = 16 := by simp [hdrT, u64s_length]
  rw [← this, List.drop_left]
  simp [bodyT, List.flatMap_append]

/-! ## The change index as cells -/

/-- Three cells per entry: id, payload offset, payload length. -/
def ixCells (ix : List (ChangeId × Nat × Nat)) : List Nat := ix.flatMap fun x => [x.1, x.2.1, x.2.2]

theorem ixCells_append (a b : List (ChangeId × Nat × Nat)) : ixCells (a ++ b) = ixCells a ++ ixCells b := by
  simp [ixCells]

theorem ixCells_length (ix : List (ChangeId × Nat × Nat)) : (ixCells ix).length = 3 * ix.length := by
  induction ix with
  | nil => rfl
  | cons x ix ih => simp only [ixCells, List.flatMap_cons] at *; simp [ih]; omega

theorem ixCells_get (ix : List (ChangeId × Nat × Nat)) : ∀ (m : Nat) (hm : m < ix.length),
    (ixCells ix)[3 * m]? = some ix[m].1 ∧ (ixCells ix)[3 * m + 1]? = some ix[m].2.1 ∧
      (ixCells ix)[3 * m + 2]? = some ix[m].2.2 := by
  induction ix with
  | nil => intro m hm; cases hm
  | cons x ix ih =>
    intro m hm
    cases m with
    | zero => simp [ixCells]
    | succ m =>
      have := ih m (by simp at hm; omega)
      simp only [ixCells, List.flatMap_cons] at this ⊢
      simp only [show 3 * (m + 1) = 3 * m + 3 by omega, show 3 * m + 3 + 1 = 3 * m + 1 + 3 by omega,
        show 3 * m + 3 + 2 = 3 * m + 2 + 3 by omega]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        show 3 * m + 3 = 3 * m + 2 + 1 by omega, show 3 * m + 1 + 3 = 3 * m + 1 + 2 + 1 by omega,
        show 3 * m + 2 + 3 = 3 * m + 2 + 2 + 1 by omega] at this ⊢
      simpa using this

/-! ## Reading the index in place -/

/-- Scan entries `k, k+1, …` (`fuel` of them) for change `i`: its offset and
length. `cell c` reads cell `c`. -/
def scanIx (cell : Nat → Nat) (i : ChangeId) : Nat → Nat → Option (Nat × Nat)
  | _, 0 => none
  | k, fuel + 1 => if cell (3 * k) == i then some (cell (3 * k + 1), cell (3 * k + 2))
      else scanIx cell i (k + 1) fuel

theorem scanIx_eq (cell : Nat → Nat) (i : ChangeId) : ∀ (l : List (ChangeId × Nat × Nat)) (k0 : Nat),
    (∀ m (hm : m < l.length), cell (3 * (k0 + m)) = l[m].1 ∧ cell (3 * (k0 + m) + 1) = l[m].2.1 ∧
      cell (3 * (k0 + m) + 2) = l[m].2.2) →
    scanIx cell i k0 l.length = (l.find? (·.1 == i)).map (·.2)
  | [], _, _ => rfl
  | x :: l, k0, H => by
    obtain ⟨h1, h2, h3⟩ := H 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h1 h2 h3
    simp only [List.length_cons, scanIx, h1, h2, h3, List.find?_cons]
    cases hx : x.1 == i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply scanIx_eq cell i l (k0 + 1)
      intro m hm
      have := H (m + 1) (by simp; omega)
      simpa [show k0 + (m + 1) = k0 + 1 + m by omega] using this
    · rfl

/-- The cell reader of a mapped table. -/
def cellM (m : Mmap) (c : Nat) : Nat := m.u64 (16 + 8 * c)

/-- **One change, read through the mapped index and objects files.** -/
def changeAtM (om xm : Mmap) (i : ChangeId) : Option CObj :=
  (scanIx (cellM xm) i 0 (xm.u64 8 / 3)).bind fun p => cobjC.decode (om.slice p.1 p.2).toList

/-- **The mapped read is `changeAt`** over the files' bytes: the objects file and
the encoded index. -/
theorem changeAtM_eq {om xm : Mmap} {ob : ByteArray} {ix : List (ChangeId × Nat × Nat)}
    (ho : om.model = ob) (hx : xm.model = encT (ixCells ix)) (hf : Fits (ixCells ix))
    (hn : (ixCells ix).length < 256 ^ 8) (i : ChangeId) :
    changeAtM om xm i = changeAt ob ix i := by
  have hcnt : xm.u64 8 / 3 = ix.length := by
    unfold Mmap.u64; rw [hx, rdU64_count hn, ixCells_length]; omega
  have hcell : ∀ c (hc : c < (ixCells ix).length), cellM xm c = (ixCells ix)[c] := by
    intro c hc; unfold cellM Mmap.u64; rw [hx]; exact rdU64_cell hf hc
  have H : ∀ m (hm : m < ix.length), cellM xm (3 * (0 + m)) = ix[m].1 ∧
      cellM xm (3 * (0 + m) + 1) = ix[m].2.1 ∧ cellM xm (3 * (0 + m) + 2) = ix[m].2.2 := by
    intro m hm
    have hl := ixCells_length ix
    obtain ⟨g1, g2, g3⟩ := ixCells_get ix m hm
    rw [Nat.zero_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g1)
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g2)
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g3)
  unfold changeAtM changeAt
  rw [hcnt, scanIx_eq (cellM xm) i ix 0 H]
  cases ix.find? (·.1 == i) with
  | none => rfl
  | some x => simp only [Option.map_some, Option.bind_some, objAt, Mmap.slice, ho]

end Mochi.Disk
