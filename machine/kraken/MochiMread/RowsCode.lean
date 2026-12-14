import MochiMread.CellComplete
import MochiMread.MemcpyComplete
import MochiMread.FillComplete
import MochiMmap.Safety
import MochiMmap.NearCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

def readerRowsBytes : List UInt8 := [0x48,0x8b,0x57,0x8,0x48,0x89,0xf1,0x48,0x83,0xfa,0xf,0x76,0x23,0x48,0x8b,0x3f,0xbe,0x8,0x0,0x0,0x0,0x48,0xc1,0xea,0x3,0x48,0x83,0xea,0x2,0xe8,0x6e,0xfc,0xff,0xff,0x48,0x39,0xc2,0x72,0xc,0x31,0xd2,0x48,0xf7,0xf1,0xc3,0xf,0x1f,0x0,0x31,0xc0,0xc3,0xe8,0x78,0xff,0xff,0xff]

theorem rows_fetch_size {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem base=some ⟨4,regular .W64 (.mov (reg .rdx .W64)
      (.mem (memory .rdi 8)))⟩ := by
  change fetchWith decodeFillScalar mem base=_
  simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem rows_fetch_width {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+4)=some ⟨3,regular .W64 (.mov (reg .rcx .W64)
      (operand .rsi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 4 (by decide) (by rfl)

theorem rows_fetch_compare {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+7)=some ⟨4,regular .W64 (.cmp (reg .rdx .W64)
      (immediate 15))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 7 (by decide) (by rfl)

theorem rows_fetch_short_branch {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+11)=some ⟨2,.branch (some .be) (base+48)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 11 (by decide)
  change some (⟨2,Kind.branch (some .be) ((base+11)+2+Int64.ofInt 35)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem rows_fetch_short_zero {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+48)=some ⟨2,regular .W32 (.xor (reg .rax .W32)
      (operand .rax .W32))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 48 (by decide) (by rfl)

theorem rows_fetch_short_return {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+50)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 50 (by decide) (by rfl)

theorem reader_rows_short (data : MachineData) (base stop : Int64) (size : UInt64)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,48,50] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (short : size.toNat ≤ 15)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchFillScalar stop (U8Result data 0) 6 ⟨data,base⟩ := by
  refine returnsWith_step (by simpa using outside 0 (by decide)) (rows_fetch_size base code) ?_
  simp_mmap_at
  simp only [sizeWord,Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (size.toNat : Int))=size := by
    simp
  rw [native]
  refine returnsWith_step (outside 4 (by decide)) (rows_fetch_width base code) ?_
  simp_mmap_at
  refine returnsWith_step (outside 7 (by decide)) (rows_fetch_compare base code) ?_
  simp_mmap_at
  refine returnsWith_step (outside 11 (by decide)) (rows_fetch_short_branch base code) ?_
  simp_mmap_at
  have equal : size.toBitVec-15#64=0#64 ↔ size.toNat=15 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : size.toNat < 15 ∨ size.toBitVec-15#64=0#64 := by
    rw [equal]
    omega
  simp only [guard,↓reduceIte,Effects.All]
  refine returnsWith_step (outside 48 (by decide)) (rows_fetch_short_zero base code) ?_
  simp_mmap_at
  intro flag
  refine returnsWith_step (outside 50 (by decide)) (rows_fetch_short_return base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,returnsWith,U8Result]

theorem rows_short_spec (bytes output : ByteArray) (width : Nat) (short : bytes.size ≤ 15) :
    (Mochi.Disk.R2.Read.rows bytes width).run output=(Except.ok 0,output) := by
  have unavailable : ¬8+8 ≤ bytes.size := by omega
  have shortFile : bytes.size < 16 := by omega
  simp [Mochi.Disk.R2.Read.rows,Mochi.Disk.rdU64,unavailable,shortFile]
  rfl

theorem reader_rows_short_refines (data : MachineData) (base stop : Int64)
    (bytes output : ByteArray) (payload : UInt64)
    (mapped : MappedBuffer data.dmem data.regs.rdi payload bytes)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,48,50] → base+.ofNat offset ≠ stop)
    (short : bytes.size ≤ 15)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchFillScalar stop (fun final => ∃ result : Nat,
      (Mochi.Disk.R2.Read.rows bytes data.regs.rsi.toNat).run output=(Except.ok result,output) ∧
      U8Result data result.toUInt64 final) 6 ⟨data,base⟩ := by
  have sizeExact : bytes.size.toUInt64.toNat=bytes.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    omega
  apply returnsWith_post_mono (h := reader_rows_short data base stop bytes.size.toUInt64 code outside
    (by simpa only [sizeExact] using mapped.sizeWord) (by omega) returnWord)
  intro final result
  exact ⟨0,rows_short_spec bytes output data.regs.rsi.toNat short,result⟩

end Mochi.Machine.Mread
