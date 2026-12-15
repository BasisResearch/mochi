import MochiMread.PutSliceSmallReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Every actual native store retains all epilogue instruction bytes from the original complete code quote. -/
theorem PutSliceSmallCopy.current_code {retained owned data base stop bytes pending counter enteredData copied current}
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter)
    (entered : PutSliceSmallEntered data base counter enteredData)
    (copy : PutSliceSmallCopy owned data enteredData base bytes pending copied current) :
    BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
  have original : ∀ address, owned address → copied.dmem.get? address=data.dmem.get? address := by
    intro address member
    exact (copy.frame address (Or.inl (Or.inl member))).trans (entered.original_frame inputs address member)
  have copiedCode := bytesAt_frame original inputs.codeOwned inputs.code
  rw [copy.memory]
  intro index bounded
  have retained := Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec
    (base.toBitVec+BitVec.ofNat 64 index) 8 (enteredData.regs.r9+UInt64.ofNat pending.size).toBitVec.toInt
    (fun slot small => put_slice_count_code_disjoint base index slot
      (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded) small)
  exact retained.trans (copiedCode index bounded)

end Mochi.Machine.Mread
