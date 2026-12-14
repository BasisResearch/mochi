import MochiMread.NumberByteResult

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The nonfull native path consumes exactly one descending source byte and updates both output globals. -/
theorem put_number_short_byte_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base : Int64) (resources : NumberOutputResources owned caller base) (byte : UInt8)
    (rest expected : List UInt8) (payload stderr : ByteArray) (output : OutputWorld)
    (input : NumberBufferInput owned caller base (byte::rest) payload data)
    (shortBuffer : payload.size < 65536) (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (errorStream : output.stderr=stderr)
    (represented : output.stdout.toList++payload.toList++(byte::rest)=expected) :
    Eventually numberMachine (NumberByteResult owned caller base stderr expected rest)
      ⟨⟨data,base+168⟩,⟨output,none⟩⟩ := by
  let length := data.regs.rdx
  have shortNative : length.toNat < 65536 := by rw [input.countRegister]; exact shortBuffer
  obtain ⟨oldByte,byteSlot⟩ := put_number_mapped_slot data.dmem base length shortNative input.mapped
  have inserted := put_number_insert_world owned data base length byte oldByte (payload.size : Int)
    ⟨output,none⟩ rfl (resources.currentCode input.toNumberBufferCore) resources.codeOwned
    (by
      intro address member
      have bits : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
      rw [bits]
      exact resources.byteDisjoint address member length.toNat shortNative)
    resources.countDisjoint shortNative rfl input.bufferRegister character byteSlot input.countWord
  apply eventually_weaken numberMachine _ _ _ ?_ inserted
  rintro final ⟨position,inserted,sameWorld⟩
  have nextInput := input.toNumberBufferCore.inserted length payload inserted shortNative
    input.countRegister.symm input.bufferBytes
  apply Or.inl
  refine ⟨position,?_,?_,payload.push byte,nextInput,?_⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact errorStream
  · rw [sameWorld]
    exact put_string_push_equation output.stdout payload byte rest expected represented

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_short_byte_world
