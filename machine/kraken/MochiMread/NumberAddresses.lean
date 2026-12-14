import MochiMread.NumberGenerationMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The emitted indexed LEA is exactly scratch-start plus its zero-based digit index. -/
theorem number_indexed_scratch (stack index : UInt64) :
    (stack+index-32).toBitVec=(stack.toBitVec-32#64)+index.toBitVec := by
  simp only [UInt64.toBitVec_add,UInt64.toBitVec_sub,show (32 : UInt64).toBitVec=32#64 by rfl,
    BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc,BitVec.add_comm index.toBitVec (-32#64),←BitVec.add_assoc]

/-- The actual sentinel is precisely one byte before the scratch array. -/
theorem number_sentinel_successor (stack : UInt64) :
    (stack-33).toBitVec+1#64=stack.toBitVec-32#64 := by
  simp only [UInt64.toBitVec_sub,show (33 : UInt64).toBitVec=33#64 by rfl,BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc]
  exact congrArg (fun value : BitVec 64 => stack.toBitVec+value) (by decide)

/-- Each descending source address is one of the actual twenty scratch slots. -/
theorem number_reverse_address (scratch : BitVec 64) (length index : Nat)
    (bounded : length ≤ 20) (inside : index < length) :
    (scratch+BitVec.ofNat 64 (length-1))-BitVec.ofNat 64 index=
      scratch+BitVec.ofNat 64 (length-1-index) := by
  calc
    (scratch+BitVec.ofNat 64 (length-1))-BitVec.ofNat 64 index=
        scratch+(BitVec.ofNat 64 (length-1)-BitVec.ofNat 64 index) := by
      simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    _=scratch+BitVec.ofNat 64 (length-1-index) := by
      rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_indexed_scratch
#print axioms Mochi.Machine.Mread.number_sentinel_successor
#print axioms Mochi.Machine.Mread.number_reverse_address
