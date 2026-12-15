import MochiMread.PutSliceSmallCopiedFrame
import MochiMmap.StoreWord

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The final native count word is exactly the original pending size plus the selected slice length. -/
theorem PutSliceSmallCopy.pending_count {retained owned data base stop bytes pending counter enteredData copied current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter enteredData)
    (copy : PutSliceSmallCopy owned data enteredData base bytes pending copied current) :
    Mem.loadInt current.dmem (base+2119776).toBitVec 8=some (pending.size+data.regs.rcx.toNat : Int) := by
  have lengthWord : enteredData.regs.r9=data.regs.rcx := by rw [entered.registers]
  have pendingSize := inputs.pending_word.1
  have fits := inputs.pendingBound
  have nativeSize : (enteredData.regs.r9+UInt64.ofNat pending.size).toNat=pending.size+data.regs.rcx.toNat := by
    rw [UInt64.toNat_add,lengthWord,pendingSize,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [copy.memory]
  have read := load_stored_u64 copied.dmem (base+2119776).toBitVec
    (enteredData.regs.r9+UInt64.ofNat pending.size).toBitVec
  change Mem.loadInt (Mem.storeInt copied.dmem (base+2119776).toBitVec 8
    (enteredData.regs.r9+UInt64.ofNat pending.size).toBitVec.toInt) (base+2119776).toBitVec 8=
      some ((enteredData.regs.r9+UInt64.ofNat pending.size).toNat : Int) at read
  simpa only [nativeSize,Int.natCast_add] using read

/-- The real byte loop and pending-count store retain the exact updated touched-counter invariant. -/
theorem PutSliceSmallCopy.counter_word {retained owned data base stop bytes pending counter enteredData copied current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter enteredData)
    (copy : PutSliceSmallCopy owned data enteredData base bytes pending copied current) :
    Mem.loadInt current.dmem (base+2119552).toBitVec 8=some (counter.toNat+data.regs.rcx.toNat : Int) := by
  have enteredCounter : Mem.loadInt enteredData.dmem (base+2119552).toBitVec 8=
      some (counter.toNat+data.regs.rcx.toNat : Int) := by
    rw [entered.memory]
    have read := load_stored_u64 (putSlicePrologueData data).dmem (base+2119552).toBitVec
      (data.regs.rcx+counter).toBitVec
    change Mem.loadInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
      (data.regs.rcx+counter).toBitVec.toInt) (base+2119552).toBitVec 8=
        some ((data.regs.rcx+counter).toNat : Int) at read
    simpa only [inputs.counter_sum.1,Int.natCast_add] using read
  calc
    Mem.loadInt current.dmem (base+2119552).toBitVec 8=
        Mem.loadInt copied.dmem (base+2119552).toBitVec 8 := by
      rw [copy.memory]
      apply Mem.loadInt_congr
      intro index bounded
      apply Mem.get?_storeInt_of_ne
      intro slot small
      exact (inputs.counterDisjoint ((base+2119776).toBitVec+BitVec.ofNat 64 slot)
        (inputs.countOwned slot small) index bounded).symm
    _ = Mem.loadInt enteredData.dmem (base+2119552).toBitVec 8 :=
      loadInt_frame _ 8 copy.frame (fun index bounded => Or.inr ⟨index,bounded,rfl⟩)
    _ = some (counter.toNat+data.regs.rcx.toNat : Int) := enteredCounter

end Mochi.Machine.Mread
