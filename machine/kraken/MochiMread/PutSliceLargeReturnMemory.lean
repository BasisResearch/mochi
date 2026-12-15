import MochiMread.PutSliceLargeEntry
import MochiMread.PutSliceClearedMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- Clearing the pending count retains every declared original caller byte after the real entry. -/
theorem PutSliceSmallEntered.large_cleared_original_frame {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceLargeInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    ∀ address, retained address →
      (putSliceClearedData current base).dmem.get? address=data.dmem.get? address := by
  intro address member
  exact (Mem.get?_storeInt_of_ne current.dmem (base+2119776).toBitVec address 8 0
    (inputs.countDisjoint address member)).trans
    (entered.large_original_frame inputs address (inputs.retainedOwned address member))

/-- The native count clear also retains the four words physically saved by the original PUSHs. -/
theorem PutSliceSmallEntered.large_cleared_saved_frame {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceLargeInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    ∀ address, PutSliceSavedBytes data address →
      (putSliceClearedData current base).dmem.get? address=(putSlicePrologueData data).dmem.get? address := by
  intro address saved
  exact (Mem.get?_storeInt_of_ne current.dmem (base+2119776).toBitVec address 8 0
    (fun slot inside => put_slice_saved_ne_owned (PutSlicePreOwned owned base) data inputs.pre_separate
      address ((base+2119776).toBitVec+BitVec.ofNat 64 slot) saved
      (Or.inl (inputs.countOwned slot inside)))).trans
    (entered.large_saved_frame inputs address saved)

/-- The real entry counter sum remains exact after the independent pending-count clear. -/
theorem PutSliceSmallEntered.large_cleared_counter_word {retained owned data base stop bytes pending counter current}
    (inputs : PutSliceLargeInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter current) :
    Mem.loadInt (putSliceClearedData current base).dmem (base+2119552).toBitVec 8=
      some (counter.toNat+data.regs.rcx.toNat : Int) := by
  have initial : Mem.loadInt current.dmem (base+2119552).toBitVec 8=
      some (counter.toNat+data.regs.rcx.toNat : Int) := by
    rw [entered.memory]
    have stored := load_stored_u64 (putSlicePrologueData data).dmem (base+2119552).toBitVec
      (data.regs.rcx+counter).toBitVec
    change Mem.loadInt (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
      (data.regs.rcx+counter).toBitVec.toInt) (base+2119552).toBitVec 8=
        some ((data.regs.rcx+counter).toNat : Int) at stored
    simpa only [inputs.counter_sum.1,Int.natCast_add] using stored
  calc
    Mem.loadInt (putSliceClearedData current base).dmem (base+2119552).toBitVec 8=
        Mem.loadInt current.dmem (base+2119552).toBitVec 8 := by
      apply Mem.loadInt_congr
      intro index bounded
      apply Mem.get?_storeInt_of_ne
      intro slot inside
      exact (inputs.counterDisjoint ((base+2119776).toBitVec+BitVec.ofNat 64 slot)
        (inputs.countOwned slot inside) index bounded).symm
    _ = some (counter.toNat+data.regs.rcx.toNat : Int) := initial

end Mochi.Machine.Mread
