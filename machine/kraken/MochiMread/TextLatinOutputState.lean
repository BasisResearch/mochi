import MochiMread.TextLatinFlushByte

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

structure TextLatinOutputState (owned : BitVec 64 → Prop) (before after : MachineData)
    (base : Int64) (pending : ByteArray) : Prop where
  frame : StringFrame owned before after
  source : after.regs.r8=before.regs.r8+1
  ending : after.regs.r9=before.regs.r9
  buffer : after.regs.r10=before.regs.r10
  descriptor : after.regs.rdi=before.regs.rdi
  pendingAt : BytesAt after.dmem (base+2118240).toBitVec pending.toList
  countWord : Mem.loadInt after.dmem (base+2118208).toBitVec 8=some (pending.size : Int)
  slots : TextLatinSlots after.dmem base
  bound : pending.size≤65536

theorem text_latin_output_state_eq_byte_state (owned : BitVec 64 → Prop) (before after : MachineData)
    (base : Int64) (pending : ByteArray) (byte : UInt8) :
    TextLatinOutputState owned before after base (textLatinStep pending byte)=
      TextLatinByteState owned before after base pending byte := by
  apply propext
  constructor
  · intro state
    exact ⟨state.frame,state.source,state.ending,state.buffer,state.descriptor,
      state.pendingAt,state.countWord,state.slots,state.bound⟩
  · intro state
    exact ⟨state.frame,state.source,state.ending,state.buffer,state.descriptor,
      state.pendingAt,state.countWord,state.slots,state.bound⟩

theorem text_latin_flush_step_trace (initial output : OutputWorld) (pending : ByteArray) (byte : UInt8)
    (stdout : output.stdout.toList=initial.stdout.toList ++ pending.toList) :
    output.stdout.toList ++ (textLatinStep ByteArray.empty byte).toList=
      initial.stdout.toList ++ (textLatinStep pending byte).toList := by
  have step := text_latin_step_append pending ByteArray.empty byte
  simp only [ByteArray.append_empty] at step
  rw [stdout,step,Mochi.Impl.BA.toList_append,List.append_assoc]

end Mochi.Machine.Mread
