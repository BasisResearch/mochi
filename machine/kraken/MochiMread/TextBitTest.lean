import MochiMread.TextBytes

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The exact emitted register-only REX.W BT RDI,62 encoding. -/
def decodeTextBitTest : List UInt8 → Option (List UInt8)
  | 0x48::0x0f::0xba::0xe7::0x3e::tail => some tail
  | _ => none

/-- BT copies the selected bit into CF, retains ZF and all data, and admits every undefined arithmetic-flag value. -/
def textBitTestInstruction (state : MachineState) : Effects :=
  .require_exec_access ⟨state.pc,state.pc+5⟩ fun _ =>
    .undefined fun flags : StatusFlags => .done
      ⟨{state.data with
        status := {flags with cf := state.data.regs.rdi.toBitVec.getLsbD 62,zf := state.data.status.zf}},state.pc+5⟩

theorem text_bit_test_decodes : decodeTextBitTest [0x48,0x0f,0xba,0xe7,0x3e]=some [] := rfl

theorem text_bit_test_reject_width : decodeTextBitTest [0x0f,0xba,0xe7,0x3e]=none := rfl

theorem text_bit_test_reject_register : decodeTextBitTest [0x48,0x0f,0xba,0xe6,0x3e]=none := rfl

theorem text_bit_test_reject_group : decodeTextBitTest [0x48,0x0f,0xba,0xef,0x3e]=none := rfl

theorem text_bit_test_reject_bit : decodeTextBitTest [0x48,0x0f,0xba,0xe7,0x3f]=none := rfl

theorem text_bit_test_effect (data : MachineData) (pc : Int64) :
    (textBitTestInstruction ⟨data,pc⟩).All
      (fun final => final.pc=pc+5 ∧ final.data.dmem=data.dmem ∧ final.data.zmms=data.zmms ∧
        final.data.regs=data.regs ∧ final.data.status.cf=data.regs.rdi.toBitVec.getLsbD 62 ∧
        final.data.status.zf=data.status.zf) := by
  simp [textBitTestInstruction,Effects.All]

end Mochi.Machine.Mread
