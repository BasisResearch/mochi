import MochiMread.TextPrologue

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- Original entry, caller saves, scratch allocation, BT and the real escaped-cell branch compose. -/
theorem text_entry_exec (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 2)
    (outside : ∀ offset : Nat, offset∈[0,1,2,6,11] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=(textPrologueData data).dmem →
      current.zmms=data.zmms → current.regs=(textPrologueData data).regs →
      current.status.cf=data.regs.rdi.toBitVec.getLsbD 62 →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if data.regs.rdi.toBitVec.getLsbD 62 then 384 else 17)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+5) ⟨data,base⟩ := by
  refine text_prologue_exec owned data base stop (fuel+2) post code codeOwned separate slots
    ⟨by simpa only [show Int64.ofNat 0=0 by rfl,Int64.add_zero] using outside 0 (by decide),
     by simpa only [show Int64.ofNat 1=(1 : Int64) by rfl] using outside 1 (by decide),
     by simpa only [show Int64.ofNat 2=(2 : Int64) by rfl] using outside 2 (by decide)⟩ ?_
  intro entered memory vectors registers
  have currentCode : BytesAt entered.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact bytesAt_frame (text_prologue_frame owned data separate) codeOwned code
  have argument : entered.regs.rdi=data.regs.rdi := by
    rw [registers,text_prologue_registers]
  refine text_bit_branch_exec entered base stop fuel post currentCode
    ⟨by simpa only [show Int64.ofNat 6=(6 : Int64) by rfl] using outside 6 (by decide),
     by simpa only [show Int64.ofNat 11=(11 : Int64) by rfl] using outside 11 (by decide)⟩ ?_
  intro current currentMemory currentVectors currentRegisters carry zero
  have result := resume current (currentMemory.trans memory) (currentVectors.trans vectors)
    (currentRegisters.trans registers) (by simpa only [argument] using carry)
  simpa only [argument] using result

end Mochi.Machine.Mread
