import MochiMread.TextStackCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem text_boundary_scalar_rejected (mem : DataMem) (base : Int64) (offset : Nat)
    (site : offset ∈ [160,243,339,376]) (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+Int64.ofNat offset)=none := by
  change fetchAuxWith decodeFillScalar
    (fun index => mem.get? ((base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (base+Int64.ofNat offset) 15 []=none
  rw [fetchAuxWith_read_congr decodeFillScalar _ (fun index => (readerPutTextBytes.drop offset)[index]?)
    (base+Int64.ofNat offset) 15 [] (by
      intro index small
      have bounded : offset+index < readerPutTextBytes.length := by
        change index < 15 at small
        change offset+index < 447
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
        omega
      have selected := code (offset+index) bounded
      have address : (base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (offset+index) := by
        simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos readerPutTextBytes (offset+index) bounded])]
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
  rcases site with rfl | rfl | rfl | rfl <;> rfl

/-- The existing DIV decoder rejects the same four current instruction sites. -/
theorem text_boundary_divide_rejected (mem : DataMem) (base : Int64) (offset : Nat)
    (site : offset ∈ [160,243,339,376]) (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    divide64Fetch mem (base+Int64.ofNat offset)=none := by
  change divide64FetchAux
    (fun index => mem.get? ((base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index)) 15 []=none
  rw [divide64_fetch_read_congr _ (fun index => (readerPutTextBytes.drop offset)[index]?) 15 [] (by
    intro index small
    have bounded : offset+index < readerPutTextBytes.length := by
      change index < 15 at small
      change offset+index < 447
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
      omega
    have selected := code (offset+index) bounded
    have address : (base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (offset+index) := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos readerPutTextBytes (offset+index) bounded])]
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
  rcases site with rfl | rfl | rfl | rfl <;> rfl

/-- The whole-string decoder also rejects each newly modeled error-helper site. -/
theorem text_string_fetch_243 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeStringScalar mem (base+243)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeStringScalar code 243 (by decide) (by rfl)

theorem text_string_cpu_243 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+243⟩=
      instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ ⟨data,base+243⟩ := by
  have scalar := text_boundary_scalar_rejected data.dmem base 243 (by decide) code
  have division := text_boundary_divide_rejected data.dmem base 243 (by decide) code
  have current : Int64.ofNat 243=(243 : Int64) := by rfl
  rw [current] at scalar division
  have first : data.dmem.get? (base+243).toBitVec=some (132 : UInt8) := by
    simpa only [Int64.toBitVec_add,show (243 : Int64).toBitVec=243#64 by rfl,
      show readerPutTextBytes[243]! =(132 : UInt8) by rfl] using code 243 (by decide)
  have noSyscall : Syscall.fetch data.dmem (base+243)=false := by
    unfold Syscall.fetch
    rw [first]
    rfl
  have scalarEngine : stepFillUsing fetchFillScalar ⟨data,base+243⟩=stepWith fetchFillScalar ⟨data,base+243⟩ := by
    apply step_fill_using_scalar
    all_goals rw [first]; decide
  have ordinary : stepReader ⟨data,base+243⟩=.unimplemented "unsupported instruction bytes" := by
    simp only [stepReader,scalar,division,scalarEngine,stepWith]
  have kernel : kernelCpu ⟨data,base+243⟩=some (.unimplemented "unsupported instruction bytes") := by
    simp only [kernelCpu,scalar,division,noSyscall,Bool.false_eq_true,↓reduceIte,ordinary]
  have fetched := text_string_fetch_243 data.dmem base code
  have original : stringCpu ⟨data,base+243⟩=some (instruction ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ ⟨data,base+243⟩) := by
    simp only [stringCpu,scalarFallbackCpu,kernel,stepWith,fetched]
  simp only [textCpu,spanErrorCpu,errorCpu,unsupportedFallbackCpu,original,optionalCpuEngine]
  rfl

theorem text_cpu_syscall (state : MachineState)
    (scalar : fetchFillScalar state.data.dmem state.pc=none)
    (division : divide64Fetch state.data.dmem state.pc=none)
    (opcode : Syscall.fetch state.data.dmem state.pc=true) : textCpu state=none := by
  have kernel := kernel_cpu_syscall state scalar division opcode
  simp only [textCpu,spanErrorCpu,errorCpu,stringCpu,unsupportedFallbackCpu,scalarFallbackCpu,kernel]

theorem text_syscall_cpu_160 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) : textCpu ⟨data,base+160⟩=none := by
  apply text_cpu_syscall
  · simpa only [show Int64.ofNat 160=(160 : Int64) by rfl] using
      text_boundary_scalar_rejected data.dmem base 160 (by decide) code
  · simpa only [show Int64.ofNat 160=(160 : Int64) by rfl] using
      text_boundary_divide_rejected data.dmem base 160 (by decide) code
  · exact text_native_syscall_fetch_160 data.dmem base code

theorem text_syscall_cpu_339 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) : textCpu ⟨data,base+339⟩=none := by
  apply text_cpu_syscall
  · simpa only [show Int64.ofNat 339=(339 : Int64) by rfl] using
      text_boundary_scalar_rejected data.dmem base 339 (by decide) code
  · simpa only [show Int64.ofNat 339=(339 : Int64) by rfl] using
      text_boundary_divide_rejected data.dmem base 339 (by decide) code
  · exact text_native_syscall_fetch_339 data.dmem base code

theorem text_syscall_cpu_376 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) : textCpu ⟨data,base+376⟩=none := by
  apply text_cpu_syscall
  · simpa only [show Int64.ofNat 376=(376 : Int64) by rfl] using
      text_boundary_scalar_rejected data.dmem base 376 (by decide) code
  · simpa only [show Int64.ofNat 376=(376 : Int64) by rfl] using
      text_boundary_divide_rejected data.dmem base 376 (by decide) code
  · exact text_native_syscall_fetch_376 data.dmem base code

end Mochi.Machine.Mread
