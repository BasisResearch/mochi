import MochiMread.Bytes
import MochiMmap.Fetch
import MochiMmap.U8At

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
open Mochi.Machine.Mmap.Encoding

theorem cell_part_fetch_0 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+.ofNat 0)=some ⟨4,regular .W64 (.mov (reg .rax .W64) (.mem (memory .rdi 8)))⟩ := by
  exact fetch_of_loaded_at code 0 (by decide) (by rfl)

theorem cell_part_fetch_4 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+.ofNat 4)=some ⟨4,regular .W64 (.cmp (reg .rax .W64) (immediate 7))⟩ := by
  exact fetch_of_loaded_at code 4 (by decide) (by rfl)

theorem cell_part_fetch_32 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+.ofNat 32)=some ⟨2,regular .W32 (.xor (reg .rax .W32) (operand .rax .W32))⟩ := by
  exact fetch_of_loaded_at code 32 (by decide) (by rfl)

theorem cell_part_fetch_34 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+.ofNat 34)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetch_of_loaded_at code 34 (by decide) (by rfl)

theorem cell_part_fetch_8 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetch mem (base+8)=some ⟨2,.branch (some .be) (base+32)⟩ := by
  apply fetch_of_loaded_at code 8 (by decide)
  change some (⟨2,Kind.branch (some .be) ((base+8)+2+22)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

/-- The compiled map-size guard returns zero before reading any short-file payload. -/
theorem cell_part_short_returns (d : MachineData) (base stop : Int64) (size : UInt64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,32,34] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (short : size.toNat ≤ 7)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d 0) 5 ⟨d,base⟩ := by
  have start : base ≠ stop := by simpa using outside 0 (by decide)
  refine returns_step start (by simpa using cell_part_fetch_0 base code) ?_
  simp_mmap_at
  simp [sizeWord,Effects.All]
  refine returns_step (outside 4 (by decide)) (cell_part_fetch_4 base code) ?_
  simp_mmap_at
  refine returns_step (outside 8 (by decide)) (cell_part_fetch_8 base code) ?_
  simp_mmap_at
  have equal : size.toBitVec-7#64=0#64 ↔ size.toNat=7 := by
    constructor
    · intro value
      have number := congrArg (fun word : BitVec 64 => (word+7#64).toNat) value
      simpa [BitVec.sub_add_cancel] using number
    · intro number
      have value : size.toBitVec=7#64 := BitVec.eq_of_toNat_eq number
      simp [value]
  split
  · simp only [Effects.All]
    refine returns_step (outside 32 (by decide)) (cell_part_fetch_32 base code) ?_
    simp_mmap_at
    intro auxiliaryFlag
    refine returns_step (outside 34 (by decide)) (cell_part_fetch_34 base code) ?_
    simp_mmap_at
    simp [returnWord,Effects.All,returns,U8Result]
  · rename_i tooLarge
    rw [equal] at tooLarge
    omega

end Mochi.Machine.Mread
