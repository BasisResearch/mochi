import MochiMread.StringByteResult

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- The nonfull path consumes one source byte and exactly extends the pending buffer. -/
theorem put_string_short_byte_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (byte : UInt8) (rest expected : List UInt8) (payload stderr : ByteArray) (output : OutputWorld)
    (input : StringLoopInput owned caller base (byte::rest) payload data)
    (shortBuffer : payload.size < 65536) (errorStream : output.stderr=stderr)
    (represented : output.stdout.toList++payload.toList++(byte::rest)=expected) :
    Eventually stringMachine (StringByteResult owned caller base stderr expected rest)
      ⟨⟨data,base+48⟩,⟨output,none⟩⟩ := by
  have shortNative : data.regs.rdx.toNat < 65536 := by rw [input.count]; exact shortBuffer
  obtain ⟨oldByte,byteSlot⟩ := put_string_mapped_slot data.dmem base data.regs.rdx shortNative input.pending.mapped
  have source : BytesAt data.dmem data.regs.r8.toBitVec (byte::(rest++[0])) := by
    simpa only [List.cons_append] using input.source
  have sourceOwned : ∀ index, index < (byte::(rest++[0])).length →
      owned (data.regs.r8.toBitVec+BitVec.ofNat 64 index) := by
    simpa only [List.cons_append] using input.sourceOwned
  have nextOwned : owned (data.regs.r8+1).toBitVec := by
    have next := sourceOwned 1 (by simp)
    exact next
  have byteDisjoint : ∀ address, owned address →
      address ≠ (base+2121648).toBitVec+data.regs.rdx.toBitVec := by
    intro address member
    have bits : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
    rw [bits]
    exact resources.bufferDisjoint address member data.regs.rdx.toNat shortNative
  have reached := put_string_insert_world owned data base data.regs.rdx byte (rest.headD 0)
    oldByte (payload.size : Int) ⟨output,none⟩ rfl (resources.currentCode input.pending.frame)
    resources.codeOwned nextOwned byteDisjoint resources.countDisjoint shortNative rfl input.buffer
    (by simpa only [List.headD_cons] using input.character) byteSlot input.pending.count
    (put_string_source_next data.dmem data.regs.r8 byte rest source)
  apply eventually_weaken stringMachine _ _ _ ?_ reached
  rintro final ⟨position,inserted,sameWorld⟩
  have nextInput := put_string_inserted_input owned caller data base payload payload data.regs.rdx byte rest
    final.cpu input.pending shortNative input.count.symm input.pending.readable source sourceOwned
    input.descriptor input.buffer inserted
  apply Or.inl
  refine ⟨position,?_,?_,payload.push byte,nextInput,?_⟩
  · rw [sameWorld]
  · rw [sameWorld]
    exact errorStream
  · rw [sameWorld]
    exact put_string_push_equation output.stdout payload byte rest expected represented

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_short_byte_world
