import MochiMread.PutSliceSmallBufferBytes

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The four real callee-save words, stated at their addresses relative to the original caller. -/
def PutSliceSavedBytes (data : MachineData) (address : BitVec 64) : Prop :=
  ∃ offset : Nat, offset∈[8,16,24,32] ∧ ∃ index : Nat, index<8 ∧
    address=data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index

/-- The native four-PUSH stack pointer is exactly thirty-two bytes below the caller. -/
theorem put_slice_saved_stack_pointer (data : MachineData) :
    (putSlicePrologueData data).regs.rsp.toBitVec=data.regs.rsp.toBitVec-32#64 := by
  change data.regs.rsp.toBitVec-8#64-8#64-8#64-8#64=data.regs.rsp.toBitVec-32#64
  simp only [BitVec.sub_sub]
  rfl

/-- Each byte of each actual saved word belongs to the original-address saved region. -/
theorem put_slice_saved_native_byte (data : MachineData) (offset index : Nat)
    (word : offset∈[0,8,16,24]) (bounded : index<8) :
    PutSliceSavedBytes data ((putSlicePrologueData data).regs.rsp.toBitVec+
      BitVec.ofNat 64 offset+BitVec.ofNat 64 index) := by
  have small : offset≤24 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at word
    omega
  refine ⟨32-offset,?_,index,bounded,?_⟩
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at word ⊢
    omega
  · have offsets : BitVec.ofNat 64 (32-offset)+BitVec.ofNat 64 offset=32#64 := by
      rw [←BitVec.ofNat_add,show 32-offset+offset=32 by omega]
    have position : data.regs.rsp.toBitVec-32#64+BitVec.ofNat 64 offset=
        data.regs.rsp.toBitVec-BitVec.ofNat 64 (32-offset) := by
      calc
        data.regs.rsp.toBitVec-32#64+BitVec.ofNat 64 offset=
            (data.regs.rsp.toBitVec-BitVec.ofNat 64 (32-offset))-BitVec.ofNat 64 offset+
              BitVec.ofNat 64 offset := by rw [BitVec.sub_sub,offsets]
        _ = data.regs.rsp.toBitVec-BitVec.ofNat 64 (32-offset) := BitVec.sub_add_cancel _ _
    rw [put_slice_saved_stack_pointer,position]

/-- Original prologue separation also protects the saved region from every later owned store byte. -/
theorem put_slice_saved_ne_owned (owned : BitVec 64 → Prop) (data : MachineData)
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (savedAddress ownedAddress : BitVec 64) (saved : PutSliceSavedBytes data savedAddress)
    (member : owned ownedAddress) : savedAddress≠ownedAddress := by
  obtain ⟨offset,listed,index,bounded,position⟩ := saved
  rw [position]
  exact (separate ownedAddress member offset listed index bounded).symm

end Mochi.Machine.Mread
