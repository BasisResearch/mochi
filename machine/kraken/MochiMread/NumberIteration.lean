import MochiMread.NumberDigitStore
import MochiMread.NumberDigitMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The low byte of the generated ASCII word is the exact native digit byte. -/
theorem number_ascii_low_byte (digit : Nat) (bounded : digit < 10) :
    (UInt64.ofNat (digit+48)).toBitVec.take 8=((digit+48).toUInt8).toBitVec := by
  rw [number_ascii_byte_lift digit bounded,UInt8.toBitVec_toUInt64]
  have low (word : BitVec 64) : word.take 8=word.setWidth 8 :=
    (BitVec.setWidth_eq_extractLsb' (by decide)).symm
  rw [low,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]

/-- The twelve real arithmetic and store instructions append one digit to native scratch RAM. -/
theorem put_number_digit_insert_exec (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → address ≠ data.regs.r8.toBitVec)
    (writable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some old)
    (outside : ∀ offset : Nat, offset ∈ [80,83,87,90,93,97,101,104,107,109,112,115] →
      base+Int64.ofNat offset ≠ stop)
    (constant : data.regs.r9=14757395258967641293) (counter : data.regs.rsi.toNat < 20)
    (resume : ∀ current : MachineData,
      current.dmem=numberDigitMemory data.dmem data.regs.r8.toBitVec (data.regs.rdi.toNat%10+48).toUInt8 →
      current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := UInt64.ofNat (data.regs.rdi.toNat%10+48)
          rcx := data.regs.rsi
          rsi := data.regs.rsi+1
          rdx := (data.regs.rdi.toNat/10).toUInt64
          r8 := data.regs.r8+1 } →
      runsWith (optionalCpuEngine numberCpu) stop post fuel
        ⟨current,base+119⟩) :
    runsWith (optionalCpuEngine numberCpu) stop post (fuel+12) ⟨data,base+80⟩ := by
  apply put_number_digit_compute_exec data base stop (fuel+1) post code
    (fun offset member => outside offset (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢; omega)) constant counter
  intro computed computeMemory computeVectors computeRegisters
  have computeCode : BytesAt computed.dmem base.toBitVec putNumberBytes := by
    simpa only [computeMemory] using code
  have slot : (computed.regs.r8-1).toBitVec=data.regs.r8.toBitVec := by
    simp only [computeRegisters,UInt64.add_sub_cancel]
  apply put_number_digit_store_exec _ number_scalar_executor computed base stop old fuel post
    computeCode (outside 115 (by decide)) (by simpa only [slot,computeMemory] using writable)
  intro stored storeMemory storeVectors storeRegisters
  have exactMemory : stored.dmem=
      numberDigitMemory data.dmem data.regs.r8.toBitVec (data.regs.rdi.toNat%10+48).toUInt8 := by
    rw [storeMemory,slot,computeMemory]
    simp only [computeRegisters,numberDigitMemory,number_ascii_low_byte (data.regs.rdi.toNat%10) (by omega)]
  apply resume stored exactMemory
  · exact storeVectors.trans computeVectors
  · simp only [storeRegisters,computeRegisters]

/-- One complete native digit iteration performs its actual scratch write and conditional back edge. -/
theorem put_number_digit_exec (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (codeOwned : ∀ index, index < putNumberBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → address ≠ data.regs.r8.toBitVec)
    (writable : Mem.loadInt data.dmem data.regs.r8.toBitVec 1=some old)
    (outside : ∀ offset : Nat, offset ∈ [80,83,87,90,93,97,101,104,107,109,112,115,119,122,125,129] →
      base+Int64.ofNat offset ≠ stop)
    (constant : data.regs.r9=14757395258967641293) (counter : data.regs.rsi.toNat < 20)
    (resume : ∀ current : MachineData,
      current.dmem=numberDigitMemory data.dmem data.regs.r8.toBitVec (data.regs.rdi.toNat%10+48).toUInt8 →
      current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := data.regs.rdi
          rcx := data.regs.rsi
          rsi := data.regs.rsi+1
          rdi := (data.regs.rdi.toNat/10).toUInt64
          rdx := (data.regs.rdi.toNat/10).toUInt64
          r8 := data.regs.r8+1 } →
      runsWith (optionalCpuEngine numberCpu) stop post fuel
        ⟨current,base+(if data.regs.rdi.toNat < 10 then 131 else 80)⟩) :
    runsWith (optionalCpuEngine numberCpu) stop post (fuel+16) ⟨data,base+80⟩ := by
  apply put_number_digit_insert_exec owned data base stop old (fuel+4) post code codeOwned
    separate writable (fun offset member => outside offset (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢; omega)) constant counter
  intro stored exactMemory storeVectors storeRegisters
  have storedCode : BytesAt stored.dmem base.toBitVec putNumberBytes := by
    rw [exactMemory]
    exact bytesAt_frame (number_digit_memory_frame data.dmem data.regs.r8.toBitVec
      (data.regs.rdi.toNat%10+48).toUInt8 owned separate) codeOwned code
  apply put_number_digit_tail_exec _ number_scalar_executor stored base stop fuel post storedCode
    (fun offset member => outside offset (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢; omega))
  intro current memory vectors registers
  have sameValue : stored.regs.rdi=data.regs.rdi := by simp only [storeRegisters]
  rw [sameValue]
  apply resume
  · exact memory.trans exactMemory
  · exact vectors.trans storeVectors
  · simp only [registers,storeRegisters]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_ascii_low_byte
#print axioms Mochi.Machine.Mread.put_number_digit_insert_exec
#print axioms Mochi.Machine.Mread.put_number_digit_exec
