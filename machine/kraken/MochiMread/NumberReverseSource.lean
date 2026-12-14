import MochiMread.NumberGenerationLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The numeric output loop reads its source bytes from descending native addresses. -/
def ReverseBytesAt (mem : DataMem) (address : BitVec 64) (bytes : List UInt8) : Prop :=
  ∀ index, index < bytes.length → mem.get? (address-BitVec.ofNat 64 index)=some bytes[index]!

/-- The reversed scratch representation supplies the original byte order at its last stored address. -/
theorem number_reverse_source (mem : DataMem) (scratch : BitVec 64) (bytes : List UInt8)
    (bounded : bytes.length ≤ 20) (source : BytesAt mem scratch bytes.reverse) :
    ReverseBytesAt mem (scratch+BitVec.ofNat 64 (bytes.length-1)) bytes := by
  intro index inside
  have selected := source (bytes.length-1-index) (by simp only [List.length_reverse]; omega)
  have address : (scratch+BitVec.ofNat 64 (bytes.length-1))-BitVec.ofNat 64 index=
      scratch+BitVec.ofNat 64 (bytes.length-1-index) := by
    calc
      (scratch+BitVec.ofNat 64 (bytes.length-1))-BitVec.ofNat 64 index=
          scratch+(BitVec.ofNat 64 (bytes.length-1)-BitVec.ofNat 64 index) := by
        simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
      _=scratch+BitVec.ofNat 64 (bytes.length-1-index) := by
        rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
  rw [address]
  have value : bytes.reverse[bytes.length-1-index]! =bytes[index]! := by
    rw [List.getElem!_eq_getElem?_getD,List.getElem?_reverse (by omega)]
    have reflected : bytes.length-1-(bytes.length-1-index)=index := by omega
    rw [reflected,List.getElem!_eq_getElem?_getD]
  rw [value] at selected
  exact selected

/-- The current descending source pointer provides exactly the byte loaded by MOVZX. -/
theorem number_reverse_head (mem : DataMem) (address : BitVec 64) (byte : UInt8)
    (rest : List UInt8) (source : ReverseBytesAt mem address (byte::rest)) :
    Mem.loadInt mem address 1=some (byte.toNat : Int) := by
  have first := source 0 (by simp)
  simp only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.sub_zero,List.getElem!_cons_zero] at first
  rw [Mem.loadInt_one,first]
  rfl

/-- One actual pointer decrement exposes precisely the next descending source suffix. -/
theorem number_reverse_tail (mem : DataMem) (address : BitVec 64) (byte : UInt8)
    (rest : List UInt8) (source : ReverseBytesAt mem address (byte::rest)) :
    ReverseBytesAt mem (address-1#64) rest := by
  intro index inside
  have next := source (1+index) (by simp only [List.length_cons]; omega)
  simpa only [BitVec.ofNat_add,show BitVec.ofNat 64 1=1#64 by rfl,BitVec.sub_sub,
    List.getElem!_cons_succ,Nat.add_comm 1,BitVec.add_comm] using next

/-- Every selected source byte is retained when the writable output buffer changes. -/
theorem number_reverse_frame {before after : DataMem} {owned : BitVec 64 → Prop}
    {address : BitVec 64} {bytes : List UInt8}
    (kept : ∀ slot, owned slot → after.get? slot=before.get? slot)
    (sourceOwned : ∀ index, index < bytes.length → owned (address-BitVec.ofNat 64 index))
    (source : ReverseBytesAt before address bytes) : ReverseBytesAt after address bytes := by
  intro index bounded
  rw [kept _ (sourceOwned index bounded)]
  exact source index bounded

/-- The descending source suffix uses only RAM already owned by the complete source. -/
theorem number_reverse_tail_owned (owned : BitVec 64 → Prop) (address : BitVec 64)
    (byte : UInt8) (rest : List UInt8)
    (sourceOwned : ∀ index, index < (byte::rest).length → owned (address-BitVec.ofNat 64 index)) :
    ∀ index, index < rest.length → owned ((address-1#64)-BitVec.ofNat 64 index) := by
  intro index bounded
  have next := sourceOwned (1+index) (by simp only [List.length_cons]; omega)
  simpa only [BitVec.ofNat_add,show BitVec.ofNat 64 1=1#64 by rfl,BitVec.sub_sub] using next

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_reverse_source
#print axioms Mochi.Machine.Mread.number_reverse_head
#print axioms Mochi.Machine.Mread.number_reverse_tail
#print axioms Mochi.Machine.Mread.number_reverse_frame
#print axioms Mochi.Machine.Mread.number_reverse_tail_owned
