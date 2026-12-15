import MochiMread.PutSliceLargeClear

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual pending-count clear as a machine-data value. -/
def putSliceClearedData (caller : MachineData) (base : Int64) : MachineData :=
  {caller with dmem := Mem.storeInt caller.dmem (base+2119776).toBitVec 8 0}

/-- The actual pending-count clear retains every code byte. -/
theorem put_slice_cleared_code (caller : MachineData) (base : Int64)
    (code : BytesAt caller.dmem base.toBitVec readerPutSliceBytes) :
    BytesAt (putSliceClearedData caller base).dmem base.toBitVec readerPutSliceBytes := by
  intro index bounded
  exact (Mem.get?_storeInt_of_ne caller.dmem (base+2119776).toBitVec
    (base.toBitVec+BitVec.ofNat 64 index) 8 0
    (fun slot inside => put_slice_count_code_disjoint base index slot
      (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded) inside)).trans
    (code index bounded)

/-- The physical pending count is exactly zero after its native clear. -/
theorem put_slice_cleared_count (caller : MachineData) (base : Int64) :
    Mem.loadInt (putSliceClearedData caller base).dmem (base+2119776).toBitVec 8=some 0 := by
  have stored := load_stored_u64 caller.dmem (base+2119776).toBitVec (0#64)
  change Mem.loadInt (Mem.storeInt caller.dmem (base+2119776).toBitVec 8 0)
    (base+2119776).toBitVec 8=some (0 : Int) at stored
  exact stored

end Mochi.Machine.Mread
