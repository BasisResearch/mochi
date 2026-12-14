import MochiMread.StringReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- One insertion advances the protected C source and the exact pending-output interpretation. -/
theorem put_string_inserted_input (owned : BitVec 64 → Prop) (caller before : MachineData)
    (base : Int64) (oldPayload payload : ByteArray) (length : UInt64) (byte : UInt8)
    (rest : List UInt8) (after : MachineState)
    (pending : StringPending owned caller base oldPayload before)
    (shortBuffer : length.toNat < 65536) (size : payload.size=length.toNat)
    (readable : BytesAt before.dmem (base+2121648).toBitVec payload.toList)
    (source : BytesAt before.dmem before.regs.r8.toBitVec (byte::(rest++[0])))
    (sourceOwned : ∀ index, index < (byte::(rest++[0])).length →
      owned (before.regs.r8.toBitVec+BitVec.ofNat 64 index))
    (descriptor : before.regs.rdi=1)
    (buffer : before.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec)
    (inserted : StringInserted owned before base length byte (rest.headD 0) after) :
    StringLoopInput owned caller base rest (payload.push byte) after.data := by
  have registers := inserted.2.2.1
  have kept := inserted.2.2.2
  have suffix := put_string_source_tail before.dmem before.regs.r8.toBitVec byte (rest++[0]) source
  have suffixOwned := put_string_source_tail_owned owned before.regs.r8.toBitVec byte (rest++[0]) sourceOwned
  have shifted : (before.regs.r8+1).toBitVec=before.regs.r8.toBitVec+1#64 := rfl
  refine ⟨StringPending.inserted pending.frame shortBuffer size readable pending.mapped inserted,?_,?_,?_,?_,?_,?_⟩
  · rw [registers,shifted]
    exact bytesAt_frame kept suffixOwned suffix
  · rw [registers,shifted]
    exact suffixOwned
  · rw [registers]
    simp only [UInt64.toNat_add,ByteArray.size_push,size]
    change (length.toNat+1)%2^64=length.toNat+1
    exact Nat.mod_eq_of_lt (by omega)
  · simpa only [registers] using descriptor
  · simpa only [registers] using buffer
  · rw [registers]
    exact parser_low_byte (rest.headD 0)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_inserted_input
