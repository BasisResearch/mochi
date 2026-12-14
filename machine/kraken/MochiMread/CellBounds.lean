import MochiMread.CellLong
import MochiMread.CellArithmetic
import MochiMread.CellSpec

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
attribute [local irreducible] returns returnsWith

/-- A raw mapping's readable byte window assembles the existing guarded word read. -/
theorem MappedBuffer.load_word {mem : DataMem} {object payload : UInt64} {bytes : ByteArray}
    (mapped : MappedBuffer mem object payload bytes) (offset : Nat)
    (bounded : offset+8 ≤ bytes.size) :
    Mem.loadInt mem (payload.toBitVec+BitVec.ofNat 64 offset) 8=
      some (Mochi.Disk.rdU64 bytes offset : Int) := by
  have window := load_int_of_byte_reads mem (payload.toBitVec+BitVec.ofNat 64 offset)
    (byteWindow (fun index => bytes[index]?.getD 0) offset 8) (by
      intro index member
      have small : index < 8 := by simpa [byteWindow] using member
      have read := mapped.byte (offset+index) (by omega)
      simpa [byteWindow,small,BitVec.ofNat_add,BitVec.add_assoc] using read)
  have count : (byteWindow (fun index => bytes[index]?.getD 0) offset 8).length=8 := by
    simp [byteWindow]
  rw [count,ofBytes_leNat,byteWindow_extract bytes offset 8 bounded] at window
  simpa only [Mochi.Disk.rdU64,ite_eq_left bounded] using window

theorem cell_part_valid_refines (bytes : ByteArray) (d : MachineData) (payload : UInt64)
    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes) (base stop helperPC : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt d.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,27,30] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (bounded : 16+8*d.regs.rsi.toNat+8 ≤ bytes.size)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 11 ⟨d,base⟩ := by
  have sizeBound : bytes.size < 2^64 := by
    have bound := mapped.lengthBound
    omega
  have guard : d.regs.rsi.toNat ≤ (2^64-1-16)/8 := by omega
  have sizeNat : bytes.size.toUInt64.toNat=bytes.size := by
    simp [Nat.toUInt64,Nat.mod_eq_of_lt sizeBound]
  have longWord : 8 ≤ bytes.size.toUInt64.toNat := by rw [sizeNat]; omega
  have count : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (bytes.size.toUInt64.toNat : Int) := by
    simpa only [sizeNat] using mapped.sizeWord
  have good : ¬ (bytes.size.toUInt64.toBitVec-8#64).toNat <
      (d.regs.rsi.toBitVec*8#64+16#64).toNat := by
    rw [cell_part_forward_guard _ _ longWord guard,sizeNat]
    exact bounded
  have position : d.regs.rsi.toBitVec*8#64+16#64=BitVec.ofNat 64 (16+8*d.regs.rsi.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [cell_position_no_wrap _ guard,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have word : Mem.loadInt d.dmem (payload.toBitVec+(d.regs.rsi.toBitVec*8#64+16#64)) 8=
      some (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat) : Int) := by
    rw [position]
    exact mapped.load_word _ bounded
  have completed := cell_part_valid_returns d base stop helperPC payload bytes.size.toUInt64
    (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat)) code helper target outside helperOutside
    count longWord good mapped.pointerWord word returnWord
  have encoded : UInt64.ofBitVec (BitVec.ofInt 64 (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat) : Int))=
      (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat)).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    change BitVec.ofInt 64 (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat) : Int)=
      BitVec.ofNat 64 (Mochi.Disk.rdU64 bytes (16+8*d.regs.rsi.toNat))
    rw [BitVec.ofInt_natCast]
  simpa only [reader_cell_in_bounds bytes d.regs.rsi.toNat sizeBound bounded,encoded] using completed

theorem cell_part_past_returns (d : MachineData) (base stop : Int64) (size : UInt64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,32,34] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (long : 8 ≤ size.toNat)
    (bad : (size.toBitVec-8#64).toNat < (d.regs.rsi.toBitVec*8#64+16#64).toNat)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d 0) 9 ⟨d,base⟩ := by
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
  · rename_i tooSmall
    rw [equal] at tooSmall
    omega
  · simp only [Effects.All]
    refine returns_step (outside 10 (by decide)) (cell_part_fetch_10 base code) ?_
    simp_mmap_at
    simp only [cell_index_address]
    refine returns_step (outside 18 (by decide)) (cell_part_fetch_18 base code) ?_
    simp_mmap_at
    refine returns_step (outside 22 (by decide)) (cell_part_fetch_22 base code) ?_
    simp_mmap_at
    refine returns_step (outside 25 (by decide)) (cell_part_fetch_25 base code) ?_
    simp_mmap_at
    have branchBad : (18446744073709551608+size.toNat)%18446744073709551616 <
        (d.regs.rsi.toNat*8+16)%18446744073709551616 := by
      simpa [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_mul] using bad
    simp only [branchBad,↓reduceIte,Effects.All]
    refine returns_step (outside 32 (by decide)) (cell_part_fetch_32 base code) ?_
    simp_mmap_at
    intro zeroFlag
    refine returns_step (outside 34 (by decide)) (cell_part_fetch_34 base code) ?_
    simp_mmap_at
    simp [returnWord,Effects.All,returns,U8Result]

theorem cell_part_past_refines (bytes : ByteArray) (d : MachineData) (payload : UInt64)
    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,32,34] → base+.ofNat offset ≠ stop)
    (long : 8 ≤ bytes.size)
    (guard : d.regs.rsi.toNat ≤ (2^64-1-16)/8)
    (past : bytes.size < 16+8*d.regs.rsi.toNat+8)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 9 ⟨d,base⟩ := by
  have sizeNat : bytes.size.toUInt64.toNat=bytes.size := by
    simp [Nat.toUInt64,Nat.mod_eq_of_lt (show bytes.size < 2^64 by omega)]
  have longWord : 8 ≤ bytes.size.toUInt64.toNat := by simpa only [sizeNat] using long
  have count : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (bytes.size.toUInt64.toNat : Int) := by
    simpa only [sizeNat] using mapped.sizeWord
  have bad : (bytes.size.toUInt64.toBitVec-8#64).toNat <
      (d.regs.rsi.toBitVec*8#64+16#64).toNat := by
    rw [cell_size_sub_no_wrap _ longWord,cell_position_no_wrap _ guard,sizeNat]
    omega
  have completed := cell_part_past_returns d base stop bytes.size.toUInt64 code outside count longWord bad returnWord
  simpa only [reader_cell_past_end bytes d.regs.rsi.toNat past,
    show (0 : Nat).toUInt64=(0 : UInt64) by decide] using completed

end Mochi.Machine.Mread
