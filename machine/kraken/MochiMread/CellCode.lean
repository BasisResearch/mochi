import MochiMread.CellShort

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
open Mochi.Machine.Mmap.Encoding

theorem cell_part_fetch_10 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+10)=some ⟨8,regular .W64 (.lea (.low .rsi .W64)
      {base := none,idx := some ⟨.rsi,.W64⟩,disp := .int64 16})⟩ := by
  exact fetch_of_loaded_at code 10 (by decide) (by rfl)

theorem cell_part_fetch_18 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+18)=some ⟨4,regular .W64 (.sub (reg .rax .W64) (immediate 8))⟩ := by
  exact fetch_of_loaded_at code 18 (by decide) (by rfl)

theorem cell_part_fetch_22 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+22)=some ⟨3,regular .W64 (.cmp (reg .rax .W64) (operand .rsi .W64))⟩ := by
  exact fetch_of_loaded_at code 22 (by decide) (by rfl)

theorem cell_part_fetch_25 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+25)=some ⟨2,.branch (some .c) (base+32)⟩ := by
  apply fetch_of_loaded_at code 25 (by decide)
  change some (⟨2,Kind.branch (some .c) ((base+25)+2+5)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem cell_part_fetch_27 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+27)=some ⟨3,regular .W64 (.mov (reg .rdi .W64) (.mem (memory .rdi 0)))⟩ := by
  exact fetch_of_loaded_at code 27 (by decide) (by rfl)

theorem cell_part_fetch_30 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+30)=some ⟨2,.branch none (base+Int64.ofInt (-16))⟩ := by
  apply fetch_of_loaded_at code 30 (by decide)
  change some (⟨2,Kind.branch none ((base+30)+2+Int64.ofInt (-48))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem cell_index_address (registers : Reg64s) (position : Std.Rco Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      {base := none,idx := some ⟨.rsi,.W64⟩,disp := .int64 16} registers position)=
      registers.rsi.toBitVec*8#64+16#64 := by
  simp [AddrExpr.interp,ConstExpr.interp,BitVec.toAddressSize,BitVec.signed,
    BitVec.take,BitVec.ofInt_add,BitVec.ofInt_mul]

end Mochi.Machine.Mread
