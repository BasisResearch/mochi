import MochiMread.SpanErrorValues
import MochiMread.SpanHeader

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The complete length/flag tail performs the actual BTR, output store and caller RET. -/
theorem span_error_finish_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (old : Int) (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (codeOwned : ∀ index, index<readerSpanBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (returnOwned : ∀ index, index<8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.r8.toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ pc : Nat, pc ∈ [152,155,159,164,167] → base+Int64.ofNat pc≠stop)
    (writable : Mem.loadInt data.dmem data.regs.r8.toBitVec 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith (optionalCpuEngine spanErrorCpu) stop
      (fun final =>
        U8Result {data with
          dmem := Mem.storeInt data.dmem data.regs.r8.toBitVec 8
            (data.regs.rax.toBitVec &&& 0x7fffffffffffffff#64).toInt}
          (UInt64.ofBitVec (data.regs.rax.toBitVec >>> 63)) final ∧
        Mem.loadInt final.data.dmem data.regs.r8.toBitVec 8=some (data.regs.rax.toNat%2^63 : Int) ∧
        ∀ address, owned address → final.data.dmem.get? address=data.dmem.get? address)
      5 ⟨data,base+152⟩ := by
  let clear := data.regs.rax.toBitVec &&& 0x7fffffffffffffff#64
  let flag := UInt64.ofBitVec (data.regs.rax.toBitVec >>> 63)
  let written := Mem.storeInt data.dmem data.regs.r8.toBitVec 8 clear.toInt
  have frame : ∀ address, owned address → written.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    exact disjoint address member
  have codeAfter : BytesAt written base.toBitVec readerSpanBytes := bytesAt_frame frame codeOwned code
  have returnAfter : Mem.loadInt written data.regs.rsp.toBitVec 8=some stop.toInt := by
    rw [loadInt_frame _ 8 frame returnOwned]
    exact returnWord
  have lengthAfter : Mem.loadInt written data.regs.r8.toBitVec 8=some (data.regs.rax.toNat%2^63 : Int) := by
    have loaded := load_stored_u64 data.dmem data.regs.r8.toBitVec clear
    change Mem.loadInt written data.regs.r8.toBitVec 8=some (clear.toNat : Int) at loaded
    rw [show clear.toNat=data.regs.rax.toNat%2^63 from span_reset_word_value data.regs.rax] at loaded
    exact loaded
  refine span_error_flag_values_exec data base stop 2 _ code
    (fun pc member => outside pc (by simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢; omega)) ?_
  intro values valueMemory valueVectors valueRegisters
  refine span_store_164_exec _ span_error_scalar_executor values base stop old 1 _
    (by simpa only [valueMemory] using code) (outside 164 (by decide))
    (by simpa only [valueMemory,valueRegisters] using writable) ?_
  intro stored storeMemory storeVectors storeRegisters
  have storedRAM : stored.dmem=written := by
    simpa only [valueMemory,valueRegisters,written,clear,UInt64.toBitVec_ofBitVec] using storeMemory
  have callerFrame : WordFrame {data with dmem := written} stored := by
    constructor
    · exact storedRAM
    · exact storeVectors.trans valueVectors
    all_goals rw [storeRegisters,valueRegisters]
  have returned := span_return_167_exec _ span_error_scalar_executor stored base stop
    (by simpa only [storedRAM] using codeAfter) (outside 167 (by decide))
    (by simpa only [storedRAM,storeRegisters,valueRegisters] using returnAfter)
  apply runsWith_post_mono (h := returned)
  intro final result
  have lifted := callerFrame.result result
  have resultFlag : stored.regs.rax=flag := by rw [storeRegisters,valueRegisters]
  refine ⟨?_,?_,?_⟩
  · simpa only [resultFlag,flag,written,clear] using lifted
  · rw [result.2.1,storedRAM]
    exact lengthAfter
  · intro address member
    rw [result.2.1,storedRAM]
    exact frame address member

end Mochi.Machine.Mread
