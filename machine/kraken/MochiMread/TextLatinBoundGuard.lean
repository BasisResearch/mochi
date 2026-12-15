import MochiMread.TextLatinBoundsSteps

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- Both actual Latin-source bounds admit the unchanged source span in seven instructions. -/
theorem text_latin_good_bounds_exec (data : MachineData) (base stop : Int64)
    (size offset : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ position : Nat, position∈[62,69,72,78,82,85,88] → base+Int64.ofNat position≠stop)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int))
    (lengthBound : data.regs.r9.toNat≤size.toNat)
    (offsetBound : offset.toNat≤size.toNat-data.regs.r9.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := size-data.regs.r9,rbp := offset} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+94⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+7) ⟨data,base+62⟩ := by
  apply text_latin_size_load_exec data base stop size (fuel+6) post code
    (outside 62 (by decide)) sizeWord
  intro loaded loadedMemory loadedVectors loadedRegisters
  apply text_latin_length_compare_exec loaded base stop (fuel+5) post
    (by simpa only [loadedMemory] using code) (outside 69 (by decide))
  intro compared comparedMemory comparedVectors comparedRegisters carry
  apply text_latin_length_branch_exec compared base stop (fuel+4) post
    (by simpa only [comparedMemory,loadedMemory] using code) (outside 72 (by decide))
  have lengthCarry : compared.status.cf=false := by
    rw [carry,loadedRegisters]
    exact decide_eq_false (Nat.not_lt_of_ge lengthBound)
  simp only [lengthCarry,Bool.false_eq_true,↓reduceIte]
  apply text_latin_offset_load_exec compared base stop offset (fuel+3) post
    (by simpa only [comparedMemory,loadedMemory] using code) (outside 78 (by decide))
    (by simpa only [comparedMemory,loadedMemory,comparedRegisters,loadedRegisters] using offsetWord)
  intro indexed indexedMemory indexedVectors indexedRegisters
  apply text_latin_remaining_exec indexed base stop (fuel+2) post
    (by simpa only [indexedMemory,comparedMemory,loadedMemory] using code) (outside 82 (by decide))
  intro remaining remainingMemory remainingVectors remainingRegisters
  apply text_latin_offset_compare_exec remaining base stop (fuel+1) post
    (by simpa only [remainingMemory,indexedMemory,comparedMemory,loadedMemory] using code)
    (outside 85 (by decide))
  intro checked checkedMemory checkedVectors checkedRegisters offsetCarry
  apply text_latin_offset_branch_exec checked base stop fuel post
    (by simpa only [checkedMemory,remainingMemory,indexedMemory,comparedMemory,loadedMemory] using code)
    (outside 88 (by decide))
  have subtract : (size-data.regs.r9).toNat=size.toNat-data.regs.r9.toNat := by
    rw [UInt64.toNat_sub]
    have sizeBound := size.toNat_lt
    have wordBound := data.regs.r9.toNat_lt
    omega
  have offsetAccepted : checked.status.cf=false := by
    rw [offsetCarry,remainingRegisters,indexedRegisters,comparedRegisters,loadedRegisters]
    simp only [subtract]
    exact decide_eq_false (Nat.not_lt_of_ge offsetBound)
  simp only [offsetAccepted,Bool.false_eq_true,↓reduceIte]
  apply resume checked
    (checkedMemory.trans (remainingMemory.trans (indexedMemory.trans (comparedMemory.trans loadedMemory))))
    (checkedVectors.trans (remainingVectors.trans (indexedVectors.trans (comparedVectors.trans loadedVectors))))
  rw [checkedRegisters,remainingRegisters,indexedRegisters,comparedRegisters,loadedRegisters]

/-- The first rejected length reaches the real damaged-table call before any source or counter access. -/
theorem text_latin_bad_length_exec (data : MachineData) (base stop : Int64)
    (size : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ position : Nat, position∈[62,69,72] → base+Int64.ofNat position≠stop)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (invalid : size.toNat<data.regs.r9.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := size} →
      runsWith (optionalCpuEngine textCpu) stop post fuel ⟨current,base+442⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+3) ⟨data,base+62⟩ := by
  apply text_latin_size_load_exec data base stop size (fuel+2) post code
    (outside 62 (by decide)) sizeWord
  intro loaded loadedMemory loadedVectors loadedRegisters
  apply text_latin_length_compare_exec loaded base stop (fuel+1) post
    (by simpa only [loadedMemory] using code) (outside 69 (by decide))
  intro compared comparedMemory comparedVectors comparedRegisters carry
  apply text_latin_length_branch_exec compared base stop fuel post
    (by simpa only [comparedMemory,loadedMemory] using code) (outside 72 (by decide))
  have rejected : compared.status.cf=true := by
    rw [carry,loadedRegisters]
    exact decide_eq_true invalid
  simp only [rejected,↓reduceIte]
  exact resume compared (comparedMemory.trans loadedMemory) (comparedVectors.trans loadedVectors)
    (comparedRegisters.trans loadedRegisters)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_good_bounds_exec
#print axioms Mochi.Machine.Mread.text_latin_bad_length_exec
