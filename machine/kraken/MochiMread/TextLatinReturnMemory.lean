import MochiMread.TextLatinBody

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem StringFrame.savedWord {owned : BitVec 64 → Prop} {caller current : MachineData}
    (frame : StringFrame owned caller current) (offset : Nat) (value : Int)
    (stackOwned : ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (word : Mem.loadInt caller.dmem (caller.regs.rsp+UInt64.ofNat offset).toBitVec 8=some value) :
    Mem.loadInt current.dmem (current.regs.rsp+UInt64.ofNat offset).toBitVec 8=some value := by
  have stack : current.regs.rsp=caller.regs.rsp := frame.registers.stack
  rw [stack]
  have kept := loadInt_frame (caller.regs.rsp+UInt64.ofNat offset).toBitVec 8 frame.memory stackOwned
  rw [kept]
  exact word

end Mochi.Machine.Mread
