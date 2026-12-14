import MochiMread.NumberSave

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- All ten actual entry instructions save the caller word and initialize the decimal loop. -/
theorem put_number_entry_exec (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (writable : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (outside : ∀ offset : Nat, offset ∈ [0,10,11,13,18,25,36,47,58,69] → base+Int64.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (data.regs.rsp.toBitVec-8#64) 8 data.regs.rbx.toBitVec.toInt →
      current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rsp := data.regs.rsp-8
          r9 := 14757395258967641293
          rsi := 0
          r8 := (data.regs.rsp-8)-32 } →
      runsWith (optionalCpuEngine numberCpu) stop post fuel ⟨current,base+80⟩) :
    runsWith (optionalCpuEngine numberCpu) stop post (fuel+10) ⟨data,base⟩ := by
  apply put_number_save_exec data base stop old (fuel+8) post code
    ⟨by simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using outside 0 (by decide),
      outside 10 (by decide)⟩ writable
  intro saved memory vectors registers
  have kept : ∀ address, owned address → saved.dmem.get? address=data.dmem.get? address := by
    intro address member
    rw [memory]
    exact Mem.get?_storeInt_of_ne _ _ address 8 _ (separate address member)
  have savedCode : BytesAt saved.dmem base.toBitVec putNumberBytes := bytesAt_frame kept codeOwned code
  apply put_number_prepare_exec _ number_scalar_executor saved base stop fuel post savedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    omega)
  intro current finalMemory finalVectors finalRegisters
  apply resume
  · exact finalMemory.trans memory
  · exact finalVectors.trans vectors
  · simp only [finalRegisters,registers]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_entry_exec
