import MochiMread.TextLatinFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem StringFrame.trans {owned : BitVec 64 → Prop} {first middle last : MachineData}
    (before : StringFrame owned first middle) (after : StringFrame owned middle last) :
    StringFrame owned first last := by
  refine ⟨⟨rfl,after.registers.vectors.trans before.registers.vectors,
    after.registers.stack.trans before.registers.stack,
    after.registers.rbx.trans before.registers.rbx,after.registers.rbp.trans before.registers.rbp,
    after.registers.r12.trans before.registers.r12,after.registers.r13.trans before.registers.r13,
    after.registers.r14.trans before.registers.r14,after.registers.r15.trans before.registers.r15⟩,?_⟩
  intro address member
  exact (after.memory address member).trans (before.memory address member)

structure TextLatinByteState (owned : BitVec 64 → Prop) (before after : MachineData)
    (base : Int64) (pending : ByteArray) (byte : UInt8) : Prop where
  frame : StringFrame owned before after
  source : after.regs.r8=before.regs.r8+1
  ending : after.regs.r9=before.regs.r9
  buffer : after.regs.r10=before.regs.r10
  descriptor : after.regs.rdi=before.regs.rdi
  pendingAt : BytesAt after.dmem (base+2118240).toBitVec (textLatinStep pending byte).toList
  countWord : Mem.loadInt after.dmem (base+2118208).toBitVec 8=some ((textLatinStep pending byte).size : Int)
  slots : TextLatinSlots after.dmem base
  bound : (textLatinStep pending byte).size≤65536

theorem TextLatinIterationResult.byteState {owned : BitVec 64 → Prop} {before after : MachineData}
    {base : Int64} {length : UInt64} {pending : ByteArray} {byte : UInt8}
    (result : TextLatinIterationResult owned before after base length pending byte)
    (slots : TextLatinSlots before.dmem base) (room : pending.size≤65534) :
    TextLatinByteState owned before after base pending byte := by
  obtain ⟨source,ending,buffer,descriptor⟩ := result.sourceRegisters
  exact ⟨result.callerFrame (StringFrame.refl owned before),source,ending,buffer,descriptor,
    result.pendingAt,result.countWord,result.slots slots,text_latin_next_pending_bound pending byte room⟩

theorem text_latin_byte_tail_world (owned : BitVec 64 → Prop) (before stored : MachineData)
    (base : Int64) (length : UInt64) (pending : ByteArray) (byte : UInt8)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt before.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (result : TextLatinByteResult owned before base length pending byte stored)
    (slots : TextLatinSlots before.dmem base) (room : pending.size≤65534) :
    Eventually textMachine
      (fun final => final.cpu.pc=
          base+(if before.regs.r9.toBitVec-(before.regs.r8+1).toBitVec==0#64 then 267 else 216) ∧
        final.world=world ∧ TextLatinByteState owned before final.cpu.data base pending byte)
      ⟨⟨stored,base+258⟩,world⟩ := by
  have storedFrame := result.callerFrame (StringFrame.refl owned before)
  obtain ⟨source,ending,buffer,descriptor⟩ := result.sourceRegisters
  have storedCode : BytesAt stored.dmem base.toBitVec readerPutTextBytes :=
    bytesAt_frame result.2.2.2.2.2 codeOwned code
  have completed := text_latin_loop_tail_world stored base world live storedCode
  apply eventually_weaken textMachine _ _ _ ?_ completed
  rintro final ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change final.cpu.pc=base+
    (if stored.regs.r9.toBitVec-(stored.regs.r8+1).toBitVec==0#64 then 267 else 216) at position
  change final.cpu.data.dmem=stored.dmem at memory
  change final.cpu.data.zmms=stored.zmms at vectors
  change final.cpu.data.regs={stored.regs with r8 := stored.regs.r8+1} at registers
  have frame : WordFrame stored final.cpu.data :=
    ⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
      by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
  refine ⟨?_,sameWorld,storedFrame.readOnly frame,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [source,ending] using position
  · rw [registers]
    exact congrArg (fun value => value+1) source
  · simpa only [registers] using ending
  · simpa only [registers] using buffer
  · simpa only [registers] using descriptor
  · rw [memory]
    exact result.2.2.2.1
  · rw [memory]
    exact result.2.2.2.2.1
  · rw [memory]
    exact result.slots slots
  · exact text_latin_next_pending_bound pending byte room

end Mochi.Machine.Mread
