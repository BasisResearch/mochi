import MochiMread.TextLatinLoopTailWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure TextLatinIterationResult (owned : BitVec 64 → Prop) (before after : MachineData)
    (base : Int64) (length : UInt64) (pending : ByteArray) (byte : UInt8) : Prop where
  memory : after.dmem=(if byte<0x80 then textLatinAsciiMemory before.dmem base length byte
    else textLatinExtendedMemory before.dmem base length byte)
  vectors : after.zmms=before.zmms
  registers : ∃ nextRax nextRdx : UInt64, after.regs={before.regs with
    rax := nextRax,rdx := nextRdx,rcx := length+1,r8 := before.regs.r8+1}
  pendingAt : BytesAt after.dmem (base+2118240).toBitVec (textLatinStep pending byte).toList
  countWord : Mem.loadInt after.dmem (base+2118208).toBitVec 8=some ((textLatinStep pending byte).size : Int)
  kept : ∀ address, owned address → after.dmem.get? address=before.dmem.get? address

theorem TextLatinIterationResult.slots {owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {length : UInt64} {pending : ByteArray} {byte : UInt8}
    (result : TextLatinIterationResult owned before after base length pending byte)
    (slots : TextLatinSlots before.dmem base) : TextLatinSlots after.dmem base := by
  rw [result.memory]
  split
  · exact text_latin_ascii_slots before.dmem base length byte slots
  · exact text_latin_extended_slots before.dmem base length byte slots

theorem text_latin_iteration_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (initial : OutputWorld) (oldFirst oldSecond : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (room : length.toNat≤65534)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countWord : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (length.toNat : Int))
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList) :
    Eventually textMachine
      (fun final => final.cpu.pc=
          base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216) ∧
        final.world=⟨initial,none⟩ ∧ TextLatinIterationResult owned data final.cpu.data base length pending byte)
      ⟨⟨data,base+216⟩,⟨initial,none⟩⟩ := by
  have prepared := text_latin_capacity_world data base length ⟨initial,none⟩ rfl code countWord (by omega)
  simp only [room,ite_true] at prepared
  apply eventually_trans textMachine _ _ _ prepared
  rintro ⟨⟨ready,pc⟩,world⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change pc=base+239 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  change ready.dmem=data.dmem at memory
  change ready.zmms=data.zmms at vectors
  change ready.regs={data.regs with rdx := length,rax := length+2,rcx := length+1} at registers
  have readyCode : BytesAt ready.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  have encoded := text_latin_byte_world owned ready base length pending byte initial oldFirst oldSecond
    (length.toNat : Int) readyCode codeOwned (by rw [registers]; exact sourceOwned)
    firstSeparate secondSeparate countSeparate room (by rw [registers]) (by rw [registers])
    (by rw [registers]; exact bufferRegister) (by rw [memory,registers]; exact readable)
    (by rw [memory]; exact firstSlot) (by rw [memory]; exact secondSlot)
    (by rw [memory]; exact countWord) size (by rw [memory]; exact pendingAt)
  apply eventually_trans textMachine _ _ _ encoded
  rintro ⟨⟨stored,pc⟩,world⟩ ⟨position,result,sameWorld⟩
  change pc=base+258 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  rcases result with ⟨storedMemory,storedVectors,⟨nextRax,nextRdx,storedRegisters⟩,represented,storedCount,frame⟩
  change stored.regs={ready.regs with rax := nextRax,rdx := nextRdx} at storedRegisters
  have storedCode : BytesAt stored.dmem base.toBitVec readerPutTextBytes :=
    bytesAt_frame frame codeOwned readyCode
  have advanced := text_latin_loop_tail_world stored base ⟨initial,none⟩ rfl storedCode
  apply eventually_weaken textMachine _ _ _ ?_ advanced
  rintro final ⟨position,⟨finalMemory,finalVectors,finalRegisters⟩,finalWorld⟩
  change final.cpu.pc=base+
    (if stored.regs.r9.toBitVec-(stored.regs.r8+1).toBitVec==0#64 then 267 else 216) at position
  change final.cpu.data.dmem=stored.dmem at finalMemory
  change final.cpu.data.zmms=stored.zmms at finalVectors
  change final.cpu.data.regs={stored.regs with r8 := stored.regs.r8+1} at finalRegisters
  refine ⟨?_,finalWorld,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [storedRegisters,registers] using position
  · rw [finalMemory,storedMemory,memory]
  · exact finalVectors.trans (storedVectors.trans vectors)
  · exact ⟨nextRax,nextRdx,by simp only [finalRegisters,storedRegisters,registers]⟩
  · rw [finalMemory]
    exact represented
  · rw [finalMemory]
    exact storedCount
  · intro address member
    rw [finalMemory,frame address member,memory]

theorem text_latin_iteration_safe (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (initial : OutputWorld) (oldFirst oldSecond : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (room : length.toNat≤65534)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countWord : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (length.toNat : Int))
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList) :
    ∀ steps, safePrefix textMachine
      (fun final => final.cpu.pc=
          base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216) ∧
        final.world=⟨initial,none⟩ ∧ TextLatinIterationResult owned data final.cpu.data base length pending byte)
      steps ⟨⟨data,base+216⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_iteration_world owned data base length pending byte initial oldFirst oldSecond
    code codeOwned sourceOwned firstSeparate secondSeparate countSeparate room bufferRegister readable firstSlot
    secondSlot countWord size pendingAt)

theorem text_latin_iteration_witness (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (pending : ByteArray) (byte : UInt8) (initial : OutputWorld) (oldFirst oldSecond : Int)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned data.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (room : length.toNat≤65534)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (firstSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+length.toBitVec) 1=some oldFirst)
    (secondSlot : Mem.loadInt data.dmem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some oldSecond)
    (countWord : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (length.toNat : Int))
    (size : pending.size=length.toNat)
    (pendingAt : BytesAt data.dmem (base+2118240).toBitVec pending.toList) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=
          base+(if data.regs.r9.toBitVec-(data.regs.r8+1).toBitVec==0#64 then 267 else 216) ∧
        final.world=⟨initial,none⟩ ∧ TextLatinIterationResult owned data final.cpu.data base length pending byte :=
  text_eventually_witness _ _ (text_latin_iteration_world owned data base length pending byte initial oldFirst oldSecond
    code codeOwned sourceOwned firstSeparate secondSeparate countSeparate room bufferRegister readable firstSlot
    secondSlot countWord size pendingAt)

end Mochi.Machine.Mread
