import MochiMread.TextRawTail

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- The actual stack release, argument move, two POPs and tail jump restore the original caller words. -/
theorem text_raw_restore_exec (data : MachineData) (base stop : Int64)
    (savedRbx savedRbp : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (rbxWord : Mem.loadInt data.dmem (data.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt data.dmem (data.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (outside : ∀ offset : Nat, offset∈[428,432,435,436,437] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rsp := data.regs.rsp+16+8+8
        rcx := data.regs.r9
        rbx := savedRbx
        rbp := savedRbp} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+Int64.ofInt (-1568)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+5) ⟨data,base+428⟩ := by
  refine text_raw_restore_prepare_exec data base stop (fuel+3) post code
    ⟨by simpa only [show Int64.ofNat 428=(428 : Int64) by rfl] using outside 428 (by decide),
     by simpa only [show Int64.ofNat 432=(432 : Int64) by rfl] using outside 432 (by decide)⟩ ?_
  intro prepared memory vectors registers
  have preparedCode : BytesAt prepared.dmem base.toBitVec readerPutTextBytes := by
    rw [memory]
    exact code
  have rbxAfter : Mem.loadInt prepared.dmem prepared.regs.rsp.toBitVec 8=some (savedRbx.toNat : Int) := by
    rw [memory,registers]
    exact rbxWord
  refine text_raw_pop_435_exec prepared base stop (savedRbx.toNat : Int) (fuel+2) post preparedCode
    (by simpa only [show Int64.ofNat 435=(435 : Int64) by rfl] using outside 435 (by decide)) rbxAfter ?_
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
  refine text_raw_pop_436_exec first base stop (savedRbp.toNat : Int) (fuel+1) post firstCode
    (by simpa only [show Int64.ofNat 436=(436 : Int64) by rfl] using outside 436 (by decide)) rbpAfter ?_
  have rbpBits : BitVec.ofInt 64 (savedRbp.toNat : Int)=savedRbp.toBitVec := by simp
  rw [rbpBits]
  let final := poppedData first .rbp savedRbp.toBitVec
  have finalCode : BytesAt final.dmem base.toBitVec readerPutTextBytes := firstCode
  refine text_raw_tail_jump_exec final base stop fuel post finalCode
    (by simpa only [show Int64.ofNat 437=(437 : Int64) by rfl] using outside 437 (by decide)) ?_
  apply resume final
  · exact memory
  · exact vectors
  · change (poppedData (poppedData prepared .rbx savedRbx.toBitVec) .rbp savedRbp.toBitVec).regs=_
    simp [poppedData,Reg64s.get64,Reg64s.set64,registers,UInt64.add_assoc,
      UInt64.add_comm,BitVec.add_assoc,BitVec.add_comm]

end Mochi.Machine.Mread
