import MochiMread.TextEscapedCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] runsWith

def textEscapedCallData (data : MachineData) (base : Int64) : MachineData :=
  let entered := textPrologueData data
  nearCallData {entered with regs := {entered.regs with
    rsi := entered.regs.rsp,rdx := entered.regs.rsp+8}} (base+397)

/-- All eight original entry instructions reach the actual span callee with the physical return word. -/
theorem text_escaped_entry_exec (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → retained (base.toBitVec+BitVec.ofNat 64 index))
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (callSlot : Mem.loadInt (textPrologueData data).dmem
      ((textPrologueData data).regs.rsp.toBitVec-8#64) 8=some old)
    (outside : ∀ position : Nat, position∈[0,1,2,6,11,384,389,392] → base+Int64.ofNat position≠stop)
    (escaped : data.regs.rdi.toBitVec.getLsbD 62=true)
    (resume : ∀ current : MachineData, current.dmem=(textEscapedCallData data base).dmem →
      current.zmms=data.zmms → current.regs=(textEscapedCallData data base).regs →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+Int64.ofInt (-1968)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+8) ⟨data,base⟩ := by
  refine text_entry_exec retained data base stop (fuel+3) post code codeOwned savesSeparate slots
    (fun position listed => outside position (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl <;> decide)) ?_
  intro entered memory vectors registers carry
  simp only [escaped,↓reduceIte]
  have enteredCode : BytesAt entered.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact bytesAt_frame (text_prologue_frame retained data savesSeparate) codeOwned code
  refine text_escaped_args_exec entered base stop (fuel+1) post enteredCode
    ⟨outside 384 (by decide),outside 389 (by decide)⟩ ?_
  intro arguments argMemory argVectors argRegisters
  have argumentsCode : BytesAt arguments.dmem base.toBitVec readerPutTextBytes := by
    rw [argMemory]
    exact enteredCode
  have slot : Mem.loadInt arguments.dmem (arguments.regs.rsp.toBitVec-8#64) 8=some old := by
    rw [argMemory,argRegisters,memory,registers]
    exact callSlot
  refine text_escaped_call_exec arguments base stop old fuel post argumentsCode
    (outside 392 (by decide)) slot ?_
  apply resume (nearCallData arguments (base+397))
  · change (nearCallData arguments (base+397)).dmem=(textEscapedCallData data base).dmem
    simp only [nearCallData,eqCallData,textEscapedCallData,argMemory,argRegisters,memory,registers]
  · exact argVectors.trans vectors
  · simp only [nearCallData,eqCallData,textEscapedCallData,argRegisters,registers]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_escaped_entry_exec
