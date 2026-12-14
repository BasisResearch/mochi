import MochiMread.PutCharAppend

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- The two buffer stores retain the original caller's protected RAM and SysV frame. -/
theorem put_char_return_frame (owned : BitVec 64 → Prop) (caller current : MachineData)
    (base : Int64) (length : UInt64) (byte : UInt8) (state : MachineState)
    (frame : WordFrame caller current)
    (result : U8Result {current with dmem := putCharMemory current.dmem base length byte} (length+1) state)
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121216).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121184).toBitVec+BitVec.ofNat 64 index) :
    ByteReturn owned caller (length+1).toUInt8 state ∧ state.data.zmms=caller.zmms := by
  have byteReturn := ByteReturn.ofWord owned result
  have kept : ∀ address, owned address →
      (putCharMemory current.dmem base length byte).get? address=caller.dmem.get? address := by
    intro address member
    unfold putCharMemory
    rw [Mem.get?_storeInt_of_ne _ _ address 8 _ (countDisjoint address member)]
    rw [Mem.get?_storeInt_of_ne _ _ address 1 _ (by
      intro index bounded
      have zero : index=0 := by omega
      subst index
      simpa only [BitVec.add_zero] using byteDisjoint address member)]
    rw [frame.memory]
  refine ⟨⟨byteReturn.value,?_,?_,byteReturn.rbx.trans frame.rbx,byteReturn.rbp.trans frame.rbp,
    byteReturn.r12.trans frame.r12,byteReturn.r13.trans frame.r13,byteReturn.r14.trans frame.r14,
    byteReturn.r15.trans frame.r15⟩,result.2.2.1.trans frame.vectors⟩
  · intro address member
    exact (byteReturn.memory address member).trans (kept address member)
  · simpa only [frame.stack] using byteReturn.stack

end Mochi.Machine.Mread.Syscall
