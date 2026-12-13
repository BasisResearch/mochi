import MochiMread.Word
import MochiMmap.MapHeaderWords
import MochiMmap.WordRef

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap

/-- The machine loader and the existing file read use the same little-endian value. -/
theorem ofBytes_leNat (bytes : List UInt8) :
    Int.ofBytes bytes=(Mochi.Disk.leNat bytes : Int) := by
  induction bytes with
  | nil => rfl
  | cons byte bytes ih =>
    simp only [Int.ofBytes_cons,Mochi.Disk.leNat,ih,Int.natCast_add,Int.natCast_mul]
    omega

/-- A guarded Lean word read fits exactly in its C uint64_t result. -/
theorem rdU64_bound (bytes : ByteArray) (index : Nat) :
    Mochi.Disk.rdU64 bytes index < 2^64 := by
  rw [←u64Ref_eq]
  unfold u64Ref
  split
  · decide
  · exact wordLoop_eight_bound bytes index

/-- The actual load/return helper refines rdU64 on the caller's guarded byte window. -/
theorem read_word_refines (bytes : ByteArray) (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec readWordBytes)
    (outside : base ≠ stop ∧ base+4 ≠ stop)
    (bounded : d.regs.rsi.toNat+8 ≤ bytes.size)
    (readable : ∀ index, index < 8 →
      Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rsi.toBitVec+BitVec.ofNat 64 index) 1=
        some ((bytes[d.regs.rsi.toNat+index]?.getD 0).toNat : Int))
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat).toUInt64) 2 ⟨d,base⟩ := by
  have window := load_int_of_byte_reads d.dmem (d.regs.rdi.toBitVec+d.regs.rsi.toBitVec)
    (byteWindow (fun index => bytes[index]?.getD 0) d.regs.rsi.toNat 8) (by
      intro index member
      have small : index < 8 := by simpa [byteWindow] using member
      simpa [byteWindow,small] using readable index small)
  have count : (byteWindow (fun index => bytes[index]?.getD 0) d.regs.rsi.toNat 8).length=8 := by
    simp [byteWindow]
  rw [count,ofBytes_leNat,byteWindow_extract bytes d.regs.rsi.toNat 8 bounded] at window
  have value : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rsi.toBitVec) 8=
      some (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat : Int) := by
    simpa only [Mochi.Disk.rdU64,ite_eq_left bounded] using window
  have encoded : UInt64.ofBitVec (BitVec.ofInt 64 (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat : Int))=
      (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    change BitVec.ofInt 64 (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat : Int)=
      BitVec.ofNat 64 (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat)
    rw [BitVec.ofInt_natCast]
  simpa only [encoded] using
    read_word_returns d base stop (Mochi.Disk.rdU64 bytes d.regs.rsi.toNat) code outside value returnWord

end Mochi.Machine.Mread
