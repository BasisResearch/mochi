import MochiMread.PutCharFailure

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The actual full-buffer completion stores the pending character and count one, then returns. -/
theorem put_char_full_finish_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (byte : UInt8) (oldByte oldCount : Int)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (codeOwned : ∀ index, index < putCharBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121216).toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121184).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [82,87,91,98] → base+.ofNat offset ≠ stop)
    (pointer : data.regs.r8=UInt64.ofBitVec (base+2121216).toBitVec)
    (count : data.regs.rdx=0) (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem (base+2121216).toBitVec 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121184).toBitVec 8=some oldCount)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result {data with dmem := putCharMemory data.dmem base 0 byte} 1)
      4 ⟨data,base+82⟩ := by
  let byteMemory := Mem.storeInt data.dmem (base+2121216).toBitVec 1 byte.toBitVec.toInt
  let finalMemory := Mem.storeInt byteMemory (base+2121184).toBitVec 8 1
  have byteFrame : ∀ address, owned address → byteMemory.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index bounded
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using byteDisjoint address member
  have finalFrame : ∀ address, owned address → finalMemory.get? address=data.dmem.get? address := by
    intro address member
    rw [Mem.get?_storeInt_of_ne byteMemory _ address 8 1 (countDisjoint address member)]
    exact byteFrame address member
  have countKept : Mem.loadInt byteMemory (base+2121184).toBitVec 8=some oldCount := by
    have unchanged : Mem.loadInt byteMemory (base+2121184).toBitVec 8=
        Mem.loadInt data.dmem (base+2121184).toBitVec 8 := by
      apply Mem.loadInt_congr
      intro index bounded
      apply Mem.get?_storeInt_of_ne
      intro byteIndex small
      have zero : byteIndex=0 := by omega
      subst byteIndex
      simp only [BitVec.add_zero]
      have different := put_char_counter_disjoint base 0 index (by decide) bounded
      simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using different
    rw [unchanged]
    exact countSlot
  refine runsWith_reader_scalar_step executor (outside 82 (by decide)) (put_char_fetch_82 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 87 (by decide)) (put_char_fetch_87 data.dmem base code) ?_
  simp_mmap_at
  simp only [pointer,count,UInt64.toBitVec_ofBitVec,show (0 : UInt64).toBitVec=0#64 by rfl,
    BitVec.add_zero,Reg64s.get_low_W8,Reg64s.get64,character,MachineData.store,byteSlot,Effects.All]
  have afterByteCode : BytesAt byteMemory base.toBitVec putCharBytes := bytesAt_frame byteFrame codeOwned code
  refine runsWith_reader_scalar_step executor (outside 91 (by decide)) (put_char_fetch_91 byteMemory base afterByteCode) ?_
  simp_mmap_at
  have countAddress : base.toBitVec+91#64+7#64+2121086#64=(base+2121184).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121184 : Int64).toBitVec=2121184#64 by rfl,BitVec.add_assoc]
    rfl
  rw [countAddress]
  have byteAddress : base.toBitVec+2121216#64=(base+2121216).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121216 : Int64).toBitVec=2121216#64 by rfl]
  have actualCount : Mem.loadInt
      (Mem.storeInt data.dmem (base.toBitVec+2121216#64) 1 byte.toBitVec.toInt)
      (base+2121184).toBitVec 8=some oldCount := by
    simpa only [byteMemory,←byteAddress] using countKept
  simp only [MachineData.store,actualCount,Effects.All]
  simp only [byteAddress]
  have finalCode : BytesAt finalMemory base.toBitVec putCharBytes := bytesAt_frame finalFrame codeOwned code
  refine runsWith_reader_scalar_step executor (outside 98 (by decide)) (put_char_fetch_98 finalMemory base finalCode) ?_
  simp_mmap_at
  have finalReturn : Mem.loadInt finalMemory data.regs.rsp.toBitVec 8=some stop.toInt := by
    rw [loadInt_frame _ 8 finalFrame stackOwned]
    exact returnWord
  simp only [finalMemory,byteMemory,Int64.toBitVec_add,
    show (2121216 : Int64).toBitVec=2121216#64 by rfl,
    show (2121184 : Int64).toBitVec=2121184#64 by rfl] at finalReturn
  rw [finalReturn]
  simp [Effects.All,runsWith,U8Result,putCharMemory,byteMemory,finalMemory]

end Mochi.Machine.Mread.Syscall
