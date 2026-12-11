import Mochi.Disk.IxSearch
import Mochi.Impl.BCodec

/-!
# C27-T-D1: rendered-output tables for the local reader

The reader's answers are written ahead, at sync time: a table of rows
(key offset, key length, value offset, value length) into one blob holding
every key and then every value, rows sorted by key bytes, so a read is a binary search over the mapped keys and one write
of the mapped value: nothing parsed. `rtFind` is the read (a scan here; the C
reader binary-searches the same sorted rows, C27-T-K).
-/

namespace Mochi.Disk

open Mochi.Impl

def rtMagic : Nat := tabMagic + 16

/-- Lexicographic order on bytes. -/
def bytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && bytesLt as bs)

/-- A row: key bytes, value bytes. -/
abbrev RRow := List UInt8 × List UInt8

/-- Every key, then every value: a binary search touches only the keys. -/
def keysOf (L : List RRow) : List UInt8 := L.flatMap (·.1)
def valsOf (L : List RRow) : List UInt8 := L.flatMap (·.2)
def rtBlob (L : List RRow) : List UInt8 := keysOf L ++ valsOf L

/-- The cells (the specification): each row's key offset and length, value
offset and length, keys from `ko` and values from `vo`. -/
def rtCells : Nat → Nat → List RRow → List Nat
  | _, _, [] => []
  | ko, vo, (k, v) :: L => ko :: k.length :: vo :: v.length :: rtCells (ko + k.length) (vo + v.length) L

/-- The writer: cells, keys and values, appended left to right. -/
def rtEncA : List (ByteArray × ByteArray) → Nat → Nat → Array Nat → ByteArray → ByteArray →
    Array Nat × ByteArray × ByteArray
  | [], _, _, cs, kb, vb => (cs, kb, vb)
  | (k, v) :: L, ko, vo, cs, kb, vb =>
    rtEncA L (ko + k.size) (vo + v.size) (((cs.push ko).push k.size).push vo |>.push v.size) (kb ++ k) (vb ++ v)

/-- The rows in the order they are written: sorted by key bytes. -/
def rtSort (rows : List (ByteArray × ByteArray)) : List (ByteArray × ByteArray) :=
  (rows.toArray.qsort fun a b => bytesLt a.1.toList b.1.toList).toList

/-- Write a table: rows sorted by key bytes; the table and the blob. -/
def rtBuild (rows : List (ByteArray × ByteArray)) : ByteArray × ByteArray :=
  let s := rtSort rows
  let K := s.foldl (fun a r => a + r.1.size) 0
  let (cs, kb, vb) := rtEncA s 0 K #[] .empty .empty
  (encTM rtMagic cs.toList, kb ++ vb)

/-- **The read**: the value's offset and length for key `k`. -/
def rtFind (t b : Mmap) (k : ByteArray) : Option (Nat × Nat) :=
  let rows := t.u64 8 / 4
  let rec go : Nat → Nat → Option (Nat × Nat)
    | _, 0 => none
    | r, f + 1 => if b.eqAt (cellM t (4 * r)) (cellM t (4 * r + 1)) k then some (cellM t (4 * r + 2), cellM t (4 * r + 3))
        else go (r + 1) f
  go 0 rows

/-! ## The read is the specification's lookup -/

theorem rtCells_length : ∀ (ko vo : Nat) (L : List RRow), (rtCells ko vo L).length = 4 * L.length
  | _, _, [] => rfl
  | ko, vo, (k, v) :: L => by simp only [rtCells, List.length_cons, rtCells_length]; omega

theorem rtCells_get : ∀ (ko vo : Nat) (L : List RRow) (r : Nat) (hr : r < L.length),
    (rtCells ko vo L)[4 * r]? = some (ko + (keysOf (L.take r)).length) ∧
    (rtCells ko vo L)[4 * r + 1]? = some L[r].1.length ∧
    (rtCells ko vo L)[4 * r + 2]? = some (vo + (valsOf (L.take r)).length) ∧
    (rtCells ko vo L)[4 * r + 3]? = some L[r].2.length
  | _, _, [], _, hr => absurd hr (Nat.not_lt_zero _)
  | ko, vo, (k, v) :: L, 0, _ => by simp [rtCells, keysOf, valsOf]
  | ko, vo, (k, v) :: L, r + 1, hr => by
    obtain ⟨h0, h1, h2, h3⟩ := rtCells_get (ko + k.length) (vo + v.length) L r (by simpa using hr)
    have ek : keysOf (((k, v) :: L).take (r + 1)) = k ++ keysOf (L.take r) := by
      simp [keysOf, List.take_succ_cons]
    have ev : valsOf (((k, v) :: L).take (r + 1)) = v ++ valsOf (L.take r) := by
      simp [valsOf, List.take_succ_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show 4 * (r + 1) = 4 * r + 4 by omega, ek]
      simp only [rtCells, List.getElem?_cons_succ, h0, List.length_append]; congr 1; omega
    · rw [show 4 * (r + 1) + 1 = 4 * r + 1 + 4 by omega]
      simp only [rtCells, List.getElem?_cons_succ, h1, List.getElem_cons_succ]
    · rw [show 4 * (r + 1) + 2 = 4 * r + 2 + 4 by omega, ev]
      simp only [rtCells, List.getElem?_cons_succ, h2, List.length_append]; congr 1; omega
    · rw [show 4 * (r + 1) + 3 = 4 * r + 3 + 4 by omega]
      simp only [rtCells, List.getElem?_cons_succ, h3, List.getElem_cons_succ]

theorem split_at (L : List RRow) (r : Nat) (hr : r < L.length) :
    L = L.take r ++ L[r] :: L.drop (r + 1) := by
  conv => lhs; rw [← List.take_append_drop r L]
  rw [List.drop_eq_getElem_cons hr]

theorem keys_split (L : List RRow) (r : Nat) (hr : r < L.length) :
    keysOf L = keysOf (L.take r) ++ (L[r].1 ++ keysOf (L.drop (r + 1))) := by
  conv => lhs; rw [split_at L r hr]
  unfold keysOf; rw [List.flatMap_append, List.flatMap_cons]

theorem vals_split (L : List RRow) (r : Nat) (hr : r < L.length) :
    valsOf L = valsOf (L.take r) ++ (L[r].2 ++ valsOf (L.drop (r + 1))) := by
  conv => lhs; rw [split_at L r hr]
  unfold valsOf; rw [List.flatMap_append, List.flatMap_cons]

theorem rtCell_of {t : Mmap} {cs : List Nat} (ht : t.model = encTM rtMagic cs) (hf : Fits cs)
    {c v : Nat} (h : cs[c]? = some v) : cellM t c = v := by
  have hl : c < cs.length := by
    rcases Nat.lt_or_ge c cs.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  unfold cellM Mmap.u64
  rw [ht, encTM_cell _ hf hl]
  exact Option.some_inj.1 ((List.getElem?_eq_getElem hl).symm.trans h)

/-- The table of rows `L`, as `rtBuild` lays it out. -/
abbrev rtTab (L : List RRow) : List Nat := rtCells 0 (keysOf L).length L

/-- What row `r`'s cells point at in the blob: its key and its value. -/
theorem rt_row {t b : Mmap} {L : List RRow} (ht : t.model = encTM rtMagic (rtTab L))
    (hb : b.model = (rtBlob L).toByteArray) (hf : Fits (rtTab L)) {r : Nat} (hr : r < L.length) :
    (b.slice (cellM t (4 * r)) (cellM t (4 * r + 1))).toList = L[r].1 ∧
    (b.slice (cellM t (4 * r + 2)) (cellM t (4 * r + 3))).toList = L[r].2 := by
  obtain ⟨h0, h1, h2, h3⟩ := rtCells_get 0 (keysOf L).length L r hr
  rw [rtCell_of ht hf h0, rtCell_of ht hf h1, rtCell_of ht hf h2, rtCell_of ht hf h3]
  unfold Mmap.slice
  rw [hb, BA.toList_extract, BA.toList_extract, BA.toList_toByteArray]
  simp only [Nat.zero_add, Nat.add_sub_cancel_left]
  constructor
  · unfold rtBlob
    rw [keys_split L r hr, List.append_assoc, List.drop_left, List.append_assoc, List.take_left]
  · unfold rtBlob
    rw [← List.drop_drop, List.drop_left, vals_split L r hr, List.drop_left, List.take_left]

theorem rtFind_go {t b : Mmap} {L : List RRow} (ht : t.model = encTM rtMagic (rtTab L))
    (hb : b.model = (rtBlob L).toByteArray) (hf : Fits (rtTab L)) (k : List UInt8) :
    ∀ (f r : Nat), r + f = L.length →
      (rtFind.go t b k.toByteArray r f).map (fun x => (b.slice x.1 x.2).toList) =
        ((L.drop r).find? (·.1 == k)).map (·.2)
  | 0, r, h => by
    rw [Nat.add_zero] at h; subst h
    simp [rtFind.go]
  | f + 1, r, h => by
    have hr : r < L.length := by omega
    obtain ⟨e1, e2⟩ := rt_row ht hb hf hr
    rw [List.drop_eq_getElem_cons hr, List.find?_cons]
    unfold rtFind.go
    have hq : (b.eqAt (cellM t (4 * r)) (cellM t (4 * r + 1)) k.toByteArray = true) ↔ L[r].1 = k := by
      rw [Mmap.eqAt_iff, Mochi.Impl.Fast.ByteArray.eq_iff_toList, e1, BA.toList_toByteArray]
    by_cases hk : L[r].1 = k
    · rw [if_pos (hq.2 hk)]; simp [hk, e2]
    · rw [if_neg (fun h => hk (hq.1 h))]
      have : (L[r].1 == k) = false := by simpa using hk
      rw [this]; exact rtFind_go ht hb hf k f (r + 1) (by omega)

/-- **The rendered-table read** (`rtFind`, and `mread`'s binary search on the
same sorted rows): the bytes it points at are the value of the first row with
key `k`, and it finds nothing when no row has that key. -/
theorem rtFind_eq {t b : Mmap} {L : List RRow} (ht : t.model = encTM rtMagic (rtTab L))
    (hb : b.model = (rtBlob L).toByteArray) (hf : Fits (rtTab L))
    (hn : (rtTab L).length < 256 ^ 8) (k : List UInt8) :
    (rtFind t b k.toByteArray).map (fun x => (b.slice x.1 x.2).toList) = (L.find? (·.1 == k)).map (·.2) := by
  unfold rtFind
  have hc : t.u64 8 / 4 = L.length := by
    unfold Mmap.u64; rw [ht, encTM_count _ hn, rtCells_length]; omega
  simp only [hc]
  simpa using rtFind_go ht hb hf k L.length 0 (by omega)

/-- The rows as bytes lists. -/
def rowsL (L : List (ByteArray × ByteArray)) : List RRow := L.map fun r => (r.1.toList, r.2.toList)

/-- The writer writes the specification's cells, keys and values. -/
theorem rtEncA_eq : ∀ (L : List (ByteArray × ByteArray)) (ko vo : Nat) (cs : Array Nat) (kb vb : ByteArray),
    (rtEncA L ko vo cs kb vb).1.toList = cs.toList ++ rtCells ko vo (rowsL L) ∧
    (rtEncA L ko vo cs kb vb).2.1.toList = kb.toList ++ keysOf (rowsL L) ∧
    (rtEncA L ko vo cs kb vb).2.2.toList = vb.toList ++ valsOf (rowsL L)
  | [], _, _, _, _, _ => by simp [rtEncA, rtCells, rowsL, keysOf, valsOf]
  | (k, v) :: L, ko, vo, cs, kb, vb => by
    obtain ⟨h1, h2, h3⟩ := rtEncA_eq L (ko + k.size) (vo + v.size)
      (((cs.push ko).push k.size).push vo |>.push v.size) (kb ++ k) (vb ++ v)
    simp only [rtEncA]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [rowsL, rtCells, ← BA.length_toList]
    · rw [h2]; simp [rowsL, keysOf, BA.toList_append]
    · rw [h3]; simp [rowsL, valsOf, BA.toList_append]

theorem foldl_size : ∀ (L : List (ByteArray × ByteArray)) (n : Nat),
    L.foldl (fun a r => a + r.1.size) n = n + (keysOf (rowsL L)).length
  | [], n => by simp [rowsL, keysOf]
  | (k, v) :: L, n => by
    rw [List.foldl_cons, foldl_size L]
    simp [rowsL, keysOf, ← BA.length_toList]; omega

/-- **Over what the builder writes**: a read of key `k` gives the value of the
first written row with key `k` (the rows' keys are distinct paths, so it is that
path's value). -/
theorem rtFind_build {rows : List (ByteArray × ByteArray)} {t b : Mmap}
    (ht : t.model = (rtBuild rows).1) (hb : b.model = (rtBuild rows).2)
    (hf : Fits (rtTab (rowsL (rtSort rows)))) (hn : (rtTab (rowsL (rtSort rows))).length < 256 ^ 8)
    (k : List UInt8) :
    (rtFind t b k.toByteArray).map (fun x => (b.slice x.1 x.2).toList) =
      ((rowsL (rtSort rows)).find? (·.1 == k)).map (·.2) := by
  obtain ⟨h1, h2, h3⟩ := rtEncA_eq (rtSort rows) 0 ((rtSort rows).foldl (fun a r => a + r.1.size) 0)
    #[] .empty .empty
  rw [foldl_size, Nat.zero_add] at h1
  refine rtFind_eq (ht.trans ?_) (hb.trans ?_) hf hn k
  · unfold rtBuild; simp only; rw [foldl_size, Nat.zero_add]; congr 1
  · unfold rtBuild; simp only
    rw [Mochi.Impl.Fast.ByteArray.eq_iff_toList, BA.toList_append, BA.toList_toByteArray, h2, h3]
    simp [rtBlob]

end Mochi.Disk
