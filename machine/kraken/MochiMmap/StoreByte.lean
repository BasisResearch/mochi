import MochiMmap.HeaderWords

namespace Mochi.Machine.Mmap

/-- The low byte of a signed byte word is the original byte. -/
theorem byte_toBytes (byte : UInt8) : Int.toBytes 1 byte.toBitVec.toInt = [byte] := by
  have h := BitVec.toInt_emod_two_pow byte.toBitVec
  change byte.toBitVec.toInt % 256 = byte.toNat at h
  simp only [Int.toBytes,Int.take,show (2:Int)^8=256 by decide,h,Int.toNat_natCast]
  simp

/-- A one-byte store reconstructs the exact unsigned source byte. -/
theorem load_stored_byte (mem : DataMem) (address : BitVec 64) (byte : UInt8) :
    Mem.loadInt (Mem.storeInt mem address 1 byte.toBitVec.toInt) address 1 = some byte.toNat := by
  rw [Mem.loadInt_storeInt mem address 1 byte.toBitVec.toInt (by decide),byte_toBytes]
  simp [Int.ofBytes]

end Mochi.Machine.Mmap
