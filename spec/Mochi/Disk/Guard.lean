import Mochi.Disk.DepsTab

/-!
# C27-T-D1: the reader's bounds checks

A damaged table can announce more rows than its file holds, or a span running
past the dependency table: the reads (`lookupM`, `readSpan`) then walk up to
2^64 cells. The reader (`tools/mread/mread.c`) refuses such tables; these are
the same reads with the same checks (`none`: the table is damaged), and on
tables written by `buildTabs` the checks never fire (`lookupMG_ok`,
`orderMG_ok`, `depsAtMG_ok`), so every proved read is unchanged.
-/

namespace Mochi.Disk

open Mochi.Impl

/-- The cells a table's file holds after its header. -/
def cellsIn (m : Mmap) : Nat := (m.size - 16) / 8

/-- The header's count is within the file. -/
def countOk (m : Mmap) : Bool := m.u64 8 ≤ cellsIn m

def lookupMG (xm : Mmap) (i : ChangeId) : Option (Option (Nat × Nat)) :=
  if countOk xm then some (lookupM xm i) else none

def orderMG (xm : Mmap) : Option (List ChangeId) :=
  if countOk xm then some (orderM xm) else none

def depsAtMG (dx ex : Mmap) (i : ChangeId) : Option (List ChangeId) :=
  if countOk dx then
    match lookupM dx i with
    | some (s, n) => if n ≤ cellsIn ex - s then some (readSpan ex s n) else none
    | none => some []
  else none

theorem encTM_size (mg : Nat) (cs : List Nat) : (encTM mg cs).size = 16 + 8 * cs.length := by
  rw [← BA.length_toList]; unfold encTM; rw [BA.toList_toByteArray]
  simp [u64s_length, bodyT_length]; omega

theorem cellsIn_encTM {m : Mmap} {mg : Nat} {cs : List Nat} (h : m.model = encTM mg cs) : cellsIn m = cs.length := by
  unfold cellsIn Mmap.size; rw [h, encTM_size]; omega

theorem countOk_encTM {m : Mmap} {mg : Nat} {cs : List Nat} (h : m.model = encTM mg cs) (hn : cs.length < 256 ^ 8) :
    countOk m = true := by
  unfold countOk; rw [cellsIn_encTM h]; unfold Mmap.u64; rw [h, encTM_count mg hn]; simp

theorem countOk_encIx {m : Mmap} {ix : List (ChangeId × Nat × Nat)} (h : m.model = encIx ix)
    (hn : (ixCells ix).length < 256 ^ 8) : countOk m = true := by
  unfold encIx at h; exact countOk_encTM h hn

theorem lookupMG_ok {xm : Mmap} {ix : List (ChangeId × Nat × Nat)} (h : xm.model = encIx ix)
    (hn : (ixCells ix).length < 256 ^ 8) (i : ChangeId) : lookupMG xm i = some (lookupM xm i) := by
  unfold lookupMG; rw [countOk_encIx h hn]; rfl

theorem orderMG_ok {xm : Mmap} {ix : List (ChangeId × Nat × Nat)} (h : xm.model = encIx ix)
    (hn : (ixCells ix).length < 256 ^ 8) : orderMG xm = some (orderM xm) := by
  unfold orderMG; rw [countOk_encIx h hn]; rfl

/-- Every span row lies inside the dependency table. -/
theorem spanRows_le : ∀ (s : Nat) (L : List (ChangeId × List ChangeId)) (x : ChangeId × Nat × Nat),
    x ∈ spanRows s L → s ≤ x.2.1 ∧ x.2.1 + x.2.2 ≤ s + (flatDeps L).length
  | _, [], _, h => by cases h
  | s, (j, ds) :: L, x, h => by
    simp only [spanRows, List.mem_cons] at h
    simp only [flatDeps, List.flatMap_cons, List.length_append] at *
    rcases h with rfl | h
    · simp
    · have := spanRows_le (s + ds.length) L x h
      unfold flatDeps at this
      constructor <;> omega

theorem depsAtMG_ok {dx ex : Mmap} {L : List (ChangeId × List ChangeId)}
    (hd : dx.model = encIx (spanRows 0 L)) (he : ex.model = encTM tabMagic (flatDeps L))
    (hfd : Fits (ixCells (spanRows 0 L))) (hnd : (ixCells (spanRows 0 L)).length < 256 ^ 8) (i : ChangeId) :
    depsAtMG dx ex i = some (depsAtM dx ex i) := by
  unfold depsAtMG depsAtM
  rw [countOk_encIx hd hnd]
  simp only [if_true]
  rw [lookupM_eq hd hfd hnd]
  cases hf : (spanRows 0 L).find? (·.1 == i) with
  | none => rfl
  | some x =>
    obtain ⟨j, s, n⟩ := x
    have hb := spanRows_le 0 L _ (List.mem_of_find?_eq_some hf)
    simp only [Option.map_some]
    rw [if_pos (by rw [cellsIn_encTM he]; simp at hb; omega)]

end Mochi.Disk
