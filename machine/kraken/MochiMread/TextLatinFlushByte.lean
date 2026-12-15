import MochiMread.TextLatinByteState

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def TextLatinFlushByteResult (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (pending : ByteArray) (byte : UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+
      (if caller.regs.r9.toBitVec-(caller.regs.r8+1).toBitVec==0#64 then 267 else 216) ∧
    final.world.status=none ∧ TextLatinByteState owned caller final.cpu.data base ByteArray.empty byte ∧
    final.world.output.stdout.toList=initial.stdout.toList ++ pending.toList ∧
    final.world.output.stderr=initial.stderr) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤pending.size ∧
      final.world.output.stdout.toList=initial.stdout.toList ++ pending.toList.take sent)

theorem text_latin_flush_byte_world (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (pending : ByteArray) (byte : UInt8)
    (resources : TextLatinFlushResources caller base pending)
    (positive : 0<pending.size) (count : caller.regs.rdx.toNat=pending.size)
    (descriptor : caller.regs.rdi=1)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned caller.regs.r8.toBitVec)
    (firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec)
    (secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+1#64)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt caller.dmem caller.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (slots : TextLatinSlots caller.dmem base)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int)) :
    Eventually textMachine (TextLatinFlushByteResult owned caller base initial pending byte)
      ⟨⟨caller,base+320⟩,⟨initial,none⟩⟩ := by
  have flushed := text_latin_flush_complete_world caller initial pending base resources positive count descriptor
  apply eventually_trans textMachine _ _ _ flushed
  intro intermediate outcome
  rcases outcome with success | failed
  · rcases intermediate with ⟨⟨current,pc⟩,⟨output,status⟩⟩
    obtain ⟨position,live,frame,indexRegister,countRegister,sameBuffer,sameSource,sameEnding,
      currentDescriptor,stdout,stderr⟩ := success
    change pc=base+239 at position
    subst pc
    change status=none at live
    subst status
    change WordFrame caller current at frame
    change current.regs.rdx=0 at indexRegister
    change current.regs.rcx=1 at countRegister
    change current.regs.r10=caller.regs.r10 at sameBuffer
    change current.regs.r8=caller.regs.r8 at sameSource
    change current.regs.r9=caller.regs.r9 at sameEnding
    change current.regs.rdi=1 at currentDescriptor
    change output.stdout.toList=initial.stdout.toList ++ pending.toList at stdout
    change output.stderr=initial.stderr at stderr
    have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes := by
      rw [frame.memory]
      exact resources.code
    have currentSlots : TextLatinSlots current.dmem base := by
      rw [frame.memory]
      exact slots
    obtain ⟨first,second,firstSlot,secondSlot⟩ := text_latin_current_slots current.dmem base 0 currentSlots (by decide)
    have encoded := text_latin_byte_world owned current base 0 ByteArray.empty byte output first second
      (pending.size : Int) currentCode codeOwned (by rw [sameSource]; exact sourceOwned)
      (by simpa only [show (0 : UInt64).toBitVec=0#64 by rfl,BitVec.add_zero] using firstSeparate)
      (by simpa only [show (0+1 : UInt64).toBitVec=1#64 by rfl] using secondSeparate)
      countSeparate (by decide) indexRegister countRegister
      (by rw [sameBuffer]; exact bufferRegister) (by rw [frame.memory,sameSource]; exact readable)
      firstSlot secondSlot (by rw [frame.memory]; exact countWord) rfl
      (by simp [BytesAt,ByteArray.toList_empty])
    apply eventually_trans textMachine _ _ _ encoded
    rintro ⟨⟨stored,pc⟩,world⟩ ⟨position,result,sameWorld⟩
    change pc=base+258 at position
    subst pc
    change world=⟨output,none⟩ at sameWorld
    subst world
    have completed := text_latin_byte_tail_world owned current stored base 0 ByteArray.empty byte
      ⟨output,none⟩ rfl currentCode codeOwned result currentSlots (by decide)
    apply eventually_weaken textMachine _ _ _ ?_ completed
    rintro final ⟨position,sameWorld,state⟩
    have callerFrame : StringFrame owned caller current := (StringFrame.refl owned caller).readOnly frame
    have rebased : TextLatinByteState owned caller final.cpu.data base ByteArray.empty byte :=
      ⟨callerFrame.trans state.frame,state.source.trans (congrArg (fun value => value+1) sameSource),
        state.ending.trans sameEnding,state.buffer.trans sameBuffer,
        state.descriptor.trans (currentDescriptor.trans descriptor.symm),
        state.pendingAt,state.countWord,state.slots,state.bound⟩
    apply Or.inl
    refine ⟨?_,?_,rebased,?_,?_⟩
    · simpa only [sameSource,sameEnding] using position
    · rw [sameWorld]
    · rw [sameWorld]
      exact stdout
    · rw [sameWorld]
      exact stderr
  · exact Eventually.done intermediate (Or.inr failed)

end Mochi.Machine.Mread
