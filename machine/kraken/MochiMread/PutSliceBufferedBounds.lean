import MochiMread.PutSliceBufferedInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The maintained natural counter invariant supplies the exact nonwrapping native sum and guard. -/
theorem PutSliceBufferedInputs.counter_sum {retained owned data base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter) :
    (data.regs.rcx+counter).toNat=counter.toNat+data.regs.rcx.toNat ∧
      (data.regs.rcx+counter).toNat≤262143 := by
  have bounded := inputs.counterBound
  have sum : (data.regs.rcx+counter).toNat=counter.toNat+data.regs.rcx.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨sum,by rw [sum]; exact bounded⟩

/-- Every admitted pending length has its exact native word and capacity bound. -/
theorem PutSliceBufferedInputs.pending_word {retained owned data base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter) :
    (UInt64.ofNat pending.size).toNat=pending.size ∧ pending.size≤65536 := by
  have fits := inputs.pendingBound
  refine ⟨?_,by omega⟩
  apply UInt64.toNat_ofNat_of_lt'
  change pending.size<2^64
  omega

end Mochi.Machine.Mread
