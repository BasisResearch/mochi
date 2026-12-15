import MochiMread.TextPackedSaved

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem text_packed_entry_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (savesSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (localsSeparate : ∀ address, owned address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index) :
    ∀ address, owned address → (textPackedData (textPrologueData data)).dmem.get? address=
      data.dmem.get? address := by
  have packed := text_packed_frame owned (textPrologueData data) localsSeparate
  have saves := text_prologue_frame owned data savesSeparate
  intro address member
  exact (packed address member).trans (saves address member)

end Mochi.Machine.Mread
