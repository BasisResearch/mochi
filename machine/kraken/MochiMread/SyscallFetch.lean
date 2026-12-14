import MochiMread.SyscallMachine

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Every tail after the actual opcode remains outside the scalar decoder. -/
theorem syscall_scalar_decode_none (pc : Int64) (tail : List UInt8) :
    decodeFillScalar pc ([0x0f,0x05]++tail)=none := by
  cases tail with
  | nil => rfl
  | cons byte rest =>
    simp [decodeFillScalar,decodeE,decodeD,decodeC,decodeOne,raw,raw.general,prefixes,
      relative,Encoding.immediate,twoByte,prefixedNop,nopPrefixes,byteForms,extraRaw,
      accumulatorByteTest,fillUnary,regOf,Prefix.width,Function.comp_def]

/-- The opcode remains outside the register-only divide decoder. -/
theorem syscall_divide_decode_none (tail : List UInt8) :
    decodeDivide64 ([0x0f,0x05]++tail)=none := by rfl

/-- A known opcode prefix rejects scalar fetch for every following memory snapshot. -/
theorem syscall_scalar_aux_none (read : Nat → Option UInt8) (pc : Int64)
    (fuel : Nat) (tail : List UInt8) :
    fetchAuxWith decodeFillScalar read pc fuel ([0x0f,0x05]++tail)=none := by
  induction fuel generalizing tail with
  | zero => simp only [fetchAuxWith,exactWith,syscall_scalar_decode_none]
  | succ fuel induction =>
    simp only [fetchAuxWith,exactWith,syscall_scalar_decode_none]
    cases read (([0x0f,0x05]++tail).length) with
    | none => rfl
    | some byte =>
      simpa only [List.append_assoc] using induction (tail++[byte])

/-- A known opcode prefix rejects divide fetch for every following memory snapshot. -/
theorem syscall_divide_aux_none (read : Nat → Option UInt8) (fuel : Nat) (tail : List UInt8) :
    divide64FetchAux read fuel ([0x0f,0x05]++tail)=none := by
  induction fuel generalizing tail with
  | zero => simp only [divide64FetchAux,divide64Exact,syscall_divide_decode_none]
  | succ fuel induction =>
    simp only [divide64FetchAux,divide64Exact,syscall_divide_decode_none]
    cases read (([0x0f,0x05]++tail).length) with
    | none => rfl
    | some byte =>
      simpa only [List.append_assoc] using induction (tail++[byte])

/-- The actual two bytes suffice to reject every ordinary scalar fetch. -/
theorem syscall_scalar_fetch_none (mem : DataMem) (pc : Int64)
    (opcode : fetch mem pc=true) : fetchFillScalar mem pc=none := by
  obtain ⟨first,second⟩ := fetch_sound mem pc opcode
  change mem.get? (pc.toBitVec+1#64)=some 0x05 at second
  change fetchAuxWith decodeFillScalar (fun index => mem.get? (pc.toBitVec+BitVec.ofNat 64 index)) pc 15 []=none
  have empty : exactWith decodeFillScalar pc []=none := by rfl
  rw [fetchAuxWith,empty]
  simp only [List.length_nil,BitVec.add_zero]
  rw [first]
  change fetchAuxWith decodeFillScalar (fun index => mem.get? (pc.toBitVec+BitVec.ofNat 64 index)) pc 14 [0x0f]=none
  have one : exactWith decodeFillScalar pc [0x0f]=none := by rfl
  rw [fetchAuxWith,one]
  simp only [List.length_singleton]
  rw [second]
  exact syscall_scalar_aux_none _ pc 13 []

/-- The actual two bytes suffice to reject every divide fetch. -/
theorem syscall_divide_fetch_none (mem : DataMem) (pc : Int64)
    (opcode : fetch mem pc=true) : divide64Fetch mem pc=none := by
  obtain ⟨first,second⟩ := fetch_sound mem pc opcode
  change mem.get? (pc.toBitVec+1#64)=some 0x05 at second
  change divide64FetchAux (fun index => mem.get? (pc.toBitVec+BitVec.ofNat 64 index)) 15 []=none
  have empty : divide64Exact []=none := by rfl
  rw [divide64FetchAux,empty]
  simp only [List.length_nil,BitVec.add_zero]
  rw [first]
  change divide64FetchAux (fun index => mem.get? (pc.toBitVec+BitVec.ofNat 64 index)) 14 [0x0f]=none
  have one : divide64Exact [0x0f]=none := by rfl
  rw [divide64FetchAux,one]
  simp only [List.length_singleton]
  rw [second]
  exact syscall_divide_aux_none _ 13 []

/-- Every actual syscall selects the external world from its current two bytes. -/
theorem kernel_cpu_current_syscall (state : MachineState)
    (opcode : fetch state.data.dmem state.pc=true) : kernelCpu state=none := by
  exact kernel_cpu_syscall state (syscall_scalar_fetch_none _ _ opcode)
    (syscall_divide_fetch_none _ _ opcode) opcode

end Mochi.Machine.Mread.Syscall
