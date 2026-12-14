import MochiMread.PutCharTail

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The zero-extended 32-bit argument retains exactly its original character byte. -/
theorem put_char_argument_byte (word : UInt64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 word.toBitVec)).take 8=word.toUInt8.toBitVec := by
  change ((word.toBitVec.setWidth 32).setWidth 64).extractLsb' 0 8=word.toBitVec.setWidth 8
  rw [BitVec.extractLsb'_setWidth_of_le (by decide),BitVec.extractLsb'_setWidth_of_le (by decide)]
  exact (BitVec.setWidth_eq_extractLsb' (by decide)).symm

/-- The entire nonfull-buffer function returns after both exact stores in nine instructions. -/
theorem put_char_short_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (length : UInt64) (oldByte : Int)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (codeOwned : ∀ index, index < putCharBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121216).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121184).toBitVec+BitVec.ofNat 64 index)
    (slotsDisjoint : ∀ index, index < 8 →
      (base+2121184).toBitVec+BitVec.ofNat 64 index ≠ (base+2121216).toBitVec+length.toBitVec)
    (outside : ∀ offset : Nat, offset ∈ [0,7,10,17,19,23,30,34,41] → base+.ofNat offset ≠ stop)
    (shortBuffer : length.toNat < 65536)
    (byteSlot : Mem.loadInt data.dmem ((base+2121216).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121184).toBitVec 8=some (length.toNat : Int))
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop
      (U8Result
        {data with
          dmem := Mem.storeInt
            (Mem.storeInt data.dmem ((base+2121216).toBitVec+length.toBitVec) 1 data.regs.rdi.toUInt8.toBitVec.toInt)
            (base+2121184).toBitVec 8 (length+1).toBitVec.toInt}
        (length+1)) 9 ⟨data,base⟩ := by
  apply put_char_entry_exec execute executor data base stop length 5 _ code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl | rfl <;> simp) countSlot
  intro prepared memory vectors registers
  have nonfull : length ≠ 65536 := by
    intro full
    rw [full] at shortBuffer
    change 65536 < 65536 at shortBuffer
    omega
  rw [ite_eq_right nonfull]
  have preparedCode : BytesAt prepared.dmem base.toBitVec putCharBytes := by simpa only [memory] using code
  have preparedStack : ∀ index, index < 8 → owned (prepared.regs.rsp.toBitVec+BitVec.ofNat 64 index) := by
    simpa only [registers] using stackOwned
  have preparedReturn : Mem.loadInt prepared.dmem prepared.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [memory,registers] using returnWord
  have byteRegister : prepared.regs.r9.toBitVec.take 8=data.regs.rdi.toUInt8.toBitVec := by
    rw [registers]
    exact put_char_argument_byte data.regs.rdi
  have completed := put_char_short_tail_exec execute executor owned prepared base stop length data.regs.rdi.toUInt8
    oldByte (length.toNat : Int) preparedCode codeOwned preparedStack byteDisjoint countDisjoint slotsDisjoint
    (fun offset member => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      rcases member with rfl | rfl | rfl | rfl | rfl <;> simp))
    (by rw [registers]) byteRegister
    (by simpa only [memory] using byteSlot) (by simpa only [memory] using countSlot) preparedReturn
  apply runsWith_post_mono (fun final result => ?_) completed
  simpa only [U8Result,memory,vectors,registers] using result

end Mochi.Machine.Mread.Syscall
