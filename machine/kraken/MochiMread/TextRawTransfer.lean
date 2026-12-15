import MochiMread.TextRawRestore

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- The original seven-instruction raw tail loads the object descriptor and restores the caller before the actual slice tail call. -/
theorem text_raw_transfer_exec (data : MachineData) (base stop : Int64)
    (size payload savedRbx savedRbp : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (payload.toNat : Int))
    (rbxWord : Mem.loadInt data.dmem (data.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt data.dmem (data.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (outside : ∀ offset : Nat, offset∈[414,421,428,432,435,436,437] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rsi := size
        rdi := payload
        rsp := data.regs.rsp+16+8+8
        rcx := data.regs.r9
        rbx := savedRbx
        rbp := savedRbp} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+Int64.ofInt (-1568)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+7) ⟨data,base+414⟩ := by
  refine text_raw_global_414_exec data base stop size (fuel+6) post code
    (by simpa only [show Int64.ofNat 414=(414 : Int64) by rfl] using outside 414 (by decide)) sizeWord ?_
  intro sized sizedMemory sizedVectors sizedRegisters
  have sizedCode : BytesAt sized.dmem base.toBitVec readerPutTextBytes := by
    rw [sizedMemory]
    exact code
  have pointerAfter : Mem.loadInt sized.dmem (base+2113872).toBitVec 8=some (payload.toNat : Int) := by
    rw [sizedMemory]
    exact pointerWord
  refine text_raw_global_421_exec sized base stop payload (fuel+5) post sizedCode
    (by simpa only [show Int64.ofNat 421=(421 : Int64) by rfl] using outside 421 (by decide)) pointerAfter ?_
  intro ready readyMemory readyVectors readyRegisters
  have readyCode : BytesAt ready.dmem base.toBitVec readerPutTextBytes := by
    rw [readyMemory]
    exact sizedCode
  have rbxAfter : Mem.loadInt ready.dmem (ready.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int) := by
    rw [readyMemory,sizedMemory,readyRegisters,sizedRegisters]
    exact rbxWord
  have rbpAfter : Mem.loadInt ready.dmem (ready.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int) := by
    rw [readyMemory,sizedMemory,readyRegisters,sizedRegisters]
    exact rbpWord
  refine text_raw_restore_exec ready base stop savedRbx savedRbp fuel post readyCode rbxAfter rbpAfter
    (fun offset listed => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl <;> decide)) ?_
  intro final finalMemory finalVectors finalRegisters
  apply resume final
  · exact finalMemory.trans (readyMemory.trans sizedMemory)
  · exact finalVectors.trans (readyVectors.trans sizedVectors)
  · rw [finalRegisters,readyRegisters,sizedRegisters]

end Mochi.Machine.Mread
