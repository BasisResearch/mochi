import MochiMread.TextLatinReturnSteps
import MochiMread.TextLatinLoopTail

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The four original epilogue instructions release scratch space, restore both saves and return to the stored caller address. -/
theorem text_latin_return_exec (data : MachineData) (base stop : Int64)
    (savedRbx savedRbp : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (rbxWord : Mem.loadInt data.dmem (data.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt data.dmem (data.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt data.dmem (data.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ offset : Nat, offset∈[267,271,272,273] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rsp := data.regs.rsp+16+8+8+8
        rbx := savedRbx
        rbp := savedRbp} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,stop⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+4) ⟨data,base+267⟩ := by
  refine text_latin_stack_release_exec data base stop (fuel+3) post code
    (by simpa only [show Int64.ofNat 267=(267 : Int64) by rfl] using outside 267 (by decide)) ?_
  intro prepared memory vectors registers
  have preparedCode : BytesAt prepared.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  have rbxAfter : Mem.loadInt prepared.dmem prepared.regs.rsp.toBitVec 8=some (savedRbx.toNat : Int) := by
    rw [memory,registers]
    exact rbxWord
  refine text_latin_pop_271_exec prepared base stop (savedRbx.toNat : Int) (fuel+2) post preparedCode
    (by simpa only [show Int64.ofNat 271=(271 : Int64) by rfl] using outside 271 (by decide)) rbxAfter ?_
  have rbxBits : BitVec.ofInt 64 (savedRbx.toNat : Int)=savedRbx.toBitVec := by simp
  rw [rbxBits]
  let first := poppedData prepared .rbx savedRbx.toBitVec
  have firstCode : BytesAt first.dmem base.toBitVec readerPutTextBytes := preparedCode
  have rbpAfter : Mem.loadInt first.dmem first.regs.rsp.toBitVec 8=some (savedRbp.toNat : Int) := by
    change Mem.loadInt prepared.dmem (prepared.regs.rsp.toBitVec+8#64) 8=some (savedRbp.toNat : Int)
    rw [memory,registers]
    have address : (data.regs.rsp+16).toBitVec+8#64=(data.regs.rsp+24).toBitVec := by
      simp only [UInt64.toBitVec_add,show (16 : UInt64).toBitVec=16#64 by rfl,
        show (24 : UInt64).toBitVec=24#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact rbpWord
  refine text_latin_pop_272_exec first base stop (savedRbp.toNat : Int) (fuel+1) post firstCode
    (by simpa only [show Int64.ofNat 272=(272 : Int64) by rfl] using outside 272 (by decide)) rbpAfter ?_
  have rbpBits : BitVec.ofInt 64 (savedRbp.toNat : Int)=savedRbp.toBitVec := by simp
  rw [rbpBits]
  let second := poppedData first .rbp savedRbp.toBitVec
  have secondCode : BytesAt second.dmem base.toBitVec readerPutTextBytes := firstCode
  have returnAfter : Mem.loadInt second.dmem second.regs.rsp.toBitVec 8=some stop.toInt := by
    change Mem.loadInt prepared.dmem (prepared.regs.rsp.toBitVec+8#64+8#64) 8=some stop.toInt
    rw [memory,registers]
    have address : (data.regs.rsp+16).toBitVec+8#64+8#64=(data.regs.rsp+32).toBitVec := by
      simp only [UInt64.toBitVec_add,show (16 : UInt64).toBitVec=16#64 by rfl,
        show (32 : UInt64).toBitVec=32#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact returnWord
  refine text_latin_ret_exec second base stop fuel post secondCode
    (by simpa only [show Int64.ofNat 273=(273 : Int64) by rfl] using outside 273 (by decide)) returnAfter ?_
  intro current currentMemory currentVectors currentRegisters
  apply resume current (currentMemory.trans memory) (currentVectors.trans vectors)
  rw [currentRegisters]
  simp [second,first,poppedData,Reg64s.get64,Reg64s.set64,registers,UInt64.add_assoc,
    UInt64.add_comm,BitVec.add_assoc,BitVec.add_comm]

end Mochi.Machine.Mread
