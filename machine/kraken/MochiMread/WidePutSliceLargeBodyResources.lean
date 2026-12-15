import MochiMread.WidePutSlicePendingComplete
import MochiMread.WidePutSliceDirectComplete
import MochiMread.WideOutputAgreement
import MochiMread.PutSliceLargeInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual pending-count clear as a machine-data value. -/
def putSliceWideClearedData (caller : MachineData) (base : Int64) : MachineData :=
  {caller with dmem := Mem.storeInt caller.dmem (base+2119776).toBitVec 8 0}

/-- The new-world cleared-data representation is exactly the existing pure native count-clear representation. -/
theorem put_slice_wide_cleared_data_eq (caller : MachineData) (base : Int64) :
    putSliceWideClearedData caller base=putSliceClearedData caller base := rfl

/-- Original resources for the pending flush followed by mapped-source direct output. -/
structure PutSliceWideLargeBodyResources (caller : MachineData) (base : Int64)
    (pending selected : ByteArray) : Prop where
  pendingResources : PutSliceWidePendingResources caller base pending
  countWord : Mem.loadInt caller.dmem (base+2119776).toBitVec 8=some (pending.size : Int)
  selectedRead : BytesAt caller.dmem caller.regs.r8.toBitVec selected.toList
  selectedSeparate : ∀ index, index<selected.size → ∀ slot, slot<8 →
    caller.regs.r8.toBitVec+BitVec.ofNat 64 index≠(base+2119776).toBitVec+BitVec.ofNat 64 slot
  selectedBound : selected.size≤262143
  selectedPositive : 0<selected.size
  selectedCount : caller.regs.r9.toNat=selected.size
  directAdmission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[793,828] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- The actual pending-count clear retains every code byte. -/
theorem put_slice_wide_cleared_code (caller : MachineData) (base : Int64)
    (code : BytesAt caller.dmem base.toBitVec readerPutSliceBytes) :
    BytesAt (putSliceWideClearedData caller base).dmem base.toBitVec readerPutSliceBytes := by
  intro index bounded
  exact (Mem.get?_storeInt_of_ne caller.dmem (base+2119776).toBitVec
    (base.toBitVec+BitVec.ofNat 64 index) 8 0
    (fun slot inside => put_slice_count_code_disjoint base index slot
      (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded) inside)).trans
    (code index bounded)

/-- The explicit source/count separation retains the selected mapped bytes after the native clear. -/
theorem PutSliceWideLargeBodyResources.cleared_source {caller base pending selected}
    (resources : PutSliceWideLargeBodyResources caller base pending selected) :
    BytesAt (putSliceWideClearedData caller base).dmem caller.regs.r8.toBitVec selected.toList := by
  intro index bounded
  exact (Mem.get?_storeInt_of_ne caller.dmem (base+2119776).toBitVec
    (caller.regs.r8.toBitVec+BitVec.ofNat 64 index) 8 0
    (fun slot inside => resources.selectedSeparate index
      (by simpa only [Mochi.Impl.BA.length_toList] using bounded) slot inside)).trans
    (resources.selectedRead index bounded)

/-- The physical pending count is exactly zero after its native clear. -/
theorem put_slice_wide_cleared_count (caller : MachineData) (base : Int64) :
    Mem.loadInt (putSliceWideClearedData caller base).dmem (base+2119776).toBitVec 8=some 0 := by
  have stored := load_stored_u64 caller.dmem (base+2119776).toBitVec (0#64)
  change Mem.loadInt (Mem.storeInt caller.dmem (base+2119776).toBitVec 8 0)
    (base+2119776).toBitVec 8=some (0 : Int) at stored
  exact stored

end Mochi.Machine.Mread
