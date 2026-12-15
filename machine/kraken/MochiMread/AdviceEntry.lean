import MochiMread.PutSliceSmallBody
import MochiMread.AdviceTick

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The whole eighteen-instruction native entry derives the source, saved frame, counter sum and both real tick branches. -/
theorem put_slice_dispatch_entry_exec (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (counter : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (counterOwned : ∀ index, index<8 → owned ((base+2119552).toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset ∈ [8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (outside : ∀ offset : Nat, offset ∈ [0,2,4,5,6,9,15,18,21,24,30,34,41,128,135,138,145,151] →
      base+Int64.ofNat offset≠stop)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (small : data.regs.rcx.toNat≤262143)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt →
      current.zmms=data.zmms →
      current.regs={(putSlicePrologueData data).regs with
        rax := data.regs.rcx+counter,
        rsi := data.regs.rsi-data.regs.rcx,
        r8 := data.regs.rdi+data.regs.rdx,
        r9 := data.regs.rcx} →
      runsWith (optionalCpuEngine errorCpu) stop post fuel ⟨current,base+(if (data.regs.rcx+counter).toNat≤262143 then 235 else 153)⟩) :
    runsWith (optionalCpuEngine errorCpu) stop post (fuel+18) ⟨data,base⟩ := by
  let prepared := putSlicePrologueData data
  have frame := put_slice_prologue_frame owned data separate
  have preparedCode := bytesAt_frame frame codeOwned code
  have preparedCounter : Mem.loadInt prepared.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int) := by
    rw [loadInt_frame _ 8 frame counterOwned]
    exact counterWord
  apply put_slice_zero_prologue_exec owned data base stop (fuel+14) post code codeOwned separate slots
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
  apply put_slice_good_guards_exec _ error_scalar_executor prepared base stop (fuel+8) post preparedCode
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by simpa only [prepared,put_slice_prologue_registers] using lengthBound)
    (by simpa only [prepared,put_slice_prologue_registers] using offsetBound)
  intro guarded guardMemory guardVectors guardRegisters
  have guardedCode : BytesAt guarded.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [guardMemory] using preparedCode
  apply put_slice_small_pointer_exec _ error_scalar_executor guarded base stop (fuel+5) post guardedCode
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by simpa only [guardRegisters,prepared,put_slice_prologue_registers] using small)
  intro pointed pointerMemory pointerVectors pointerRegisters
  have pointerRAM : pointed.dmem=prepared.dmem := pointerMemory.trans guardMemory
  have pointerRegs : pointed.regs={prepared.regs with
      rsi := data.regs.rsi-data.regs.rcx,
      r8 := data.regs.rdi+data.regs.rdx,
      r9 := data.regs.rcx} := by
    rw [pointerRegisters,guardRegisters]
    simp only [prepared,put_slice_prologue_registers]
  apply put_slice_tick_dispatch_exec _ error_scalar_executor pointed base stop counter fuel post
    (by simpa only [pointerRAM] using preparedCode)
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by simpa only [pointerRAM] using preparedCounter)
  intro current memory vectors registers
  have next := resume current
    (by simpa only [pointerRAM,pointerRegs,prepared,put_slice_prologue_registers] using memory)
    (vectors.trans (pointerVectors.trans (guardVectors.trans (put_slice_prologue_vectors data))))
    (by simpa only [pointerRegs,prepared,put_slice_prologue_registers] using registers)
  simpa only [pointerRegs,prepared,put_slice_prologue_registers] using next

end Mochi.Machine.Mread
