import Mochi.Disk.RTab2Read
import Mochi.Disk.IxFmt
import MochiMread.Buffer
import MochiMread.CellShort

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap

/-- The C reader's overflow guard preserves the existing mapped-table cell read. -/
theorem reader_cell_eq (m : Mochi.Disk.Mmap) (index : Nat)
    (sizeBound : m.model.size < 2^63) :
    Mochi.Disk.R2.Read.cell m.model index=Mochi.Disk.cellM m index := by
  unfold Mochi.Disk.R2.Read.cell Mochi.Disk.cellM Mochi.Disk.Mmap.u64
  split
  · rename_i large
    unfold Mochi.Disk.rdU64
    rw [ite_eq_right (by omega)]
  · rfl


/-- Every short table has zero at every guarded cell index. -/
theorem reader_cell_short (bytes : ByteArray) (index : Nat) (short : bytes.size ≤ 7) :
    Mochi.Disk.R2.Read.cell bytes index=0 := by
  unfold Mochi.Disk.R2.Read.cell
  split
  · rfl
  · unfold Mochi.Disk.rdU64
    rw [ite_eq_right (by omega)]

/-- The actual short-file machine path refines the existing guarded Lean cell read. -/
theorem cell_part_short_refines (bytes : ByteArray) (d : MachineData) (payload : UInt64)
    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,32,34] → base+.ofNat offset ≠ stop)
    (short : bytes.size ≤ 7)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 5 ⟨d,base⟩ := by
  have sizeNat : bytes.size.toUInt64.toNat=bytes.size := by
    simp [Nat.toUInt64,Nat.mod_eq_of_lt (show bytes.size < 2^64 by omega)]
  have count : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (bytes.size.toUInt64.toNat : Int) := by
    simpa only [sizeNat] using mapped.sizeWord
  have completed := cell_part_short_returns d base stop bytes.size.toUInt64 code outside count
    (by simpa only [sizeNat] using short) returnWord
  simpa only [reader_cell_short bytes d.regs.rsi.toNat short,
    show (0 : Nat).toUInt64=(0 : UInt64) by decide] using completed

end Mochi.Machine.Mread
