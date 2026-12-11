import Mochi.Disk.IxWrite
import Mochi.Disk.IxSearch
import Mochi.Impl.Fast.LoadB
import Mochi.Impl.Fast.CkptB
/-!
# Table cells written from arrays (C27-T-M2)

`IxFmt.bodyT` builds the bytes as a list (about 32 bytes of heap per byte); these
write the same bytes (`cellsBA_eq`, `encTMA_eq`, `appendCellsA_eq`) straight into a
byte array, for the reader's tables of a large store.
-/

namespace Mochi.Disk
open Mochi.Impl
def pushU64 (b : ByteArray) (n : Nat) : ByteArray := (u64s n).foldl ByteArray.push b

theorem foldl_push_toList (l : List UInt8) : ∀ b : ByteArray, (l.foldl ByteArray.push b).toList = b.toList ++ l := by
  induction l with
  | nil => intro b; simp
  | cons x l ih => intro b; simp only [List.foldl_cons]; rw [ih]; simp [BA.toList_push]

theorem foldl_pushU64 (cs : List Nat) : ∀ b : ByteArray, (cs.foldl pushU64 b).toList = b.toList ++ bodyT cs := by
  induction cs with
  | nil => intro b; simp [bodyT]
  | cons c cs ih => intro b; simp only [List.foldl_cons]; rw [ih, pushU64, foldl_push_toList]; simp [bodyT]

def cellsBA (cs : Array Nat) : ByteArray := cs.foldl pushU64 (ByteArray.emptyWithCapacity (8 * cs.size))

theorem cellsBA_eq (cs : Array Nat) : cellsBA cs = cellsB cs.toList := by
  rw [Mochi.Impl.Fast.ByteArray.eq_iff_toList, cellsBA, ← Array.foldl_toList, foldl_pushU64, cellsB, Mochi.Impl.Fast.toList_toByteArray]
  simp

/-- A whole table from an array of cells (`encTM`), written without lists. -/
def encTMA (mg : Nat) (cs : Array Nat) : ByteArray := cellsBA (#[mg, cs.size] ++ cs)

theorem encTMA_eq (mg : Nat) (cs : Array Nat) : encTMA mg cs = encTM mg cs.toList := by
  rw [encTMA, cellsBA_eq, encTM, cellsB]
  simp [bodyT]

/-- `appendCells` with the cells encoded by `cellsBA` (equal bytes, `cellsBA_eq`). -/
def appendCellsA (path : String) (mg old : Nat) (cs : Array Nat) : IO Bool := do
  if cs.isEmpty then return true
  if (← writePath path (cellsBA cs) 1) != 0 then return false
  if !(← fsyncPath path) then return false
  if (← writePath path (hdrB mg (old + cs.size)) 0) != 0 then return false
  fsyncPath path

/-- The same file calls as `appendCells` on the list. -/
theorem appendCellsA_eq (path : String) (mg old : Nat) (cs : Array Nat) :
    appendCellsA path mg old cs = appendCells path mg old cs.toList := by
  have h : (cs.size = 0) = (cs = #[]) := propext Array.size_eq_zero_iff
  simp only [appendCellsA, appendCells, cellsBA_eq, Array.isEmpty_iff_size_eq_zero,
    List.isEmpty_iff, Array.toList_eq_nil_iff, Array.length_toList, h]
end Mochi.Disk
