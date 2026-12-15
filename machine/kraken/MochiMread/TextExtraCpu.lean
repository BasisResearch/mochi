import MochiMread.TextBitCpu
import MochiMread.TextNativeFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem text_extra_scalar_rejected (mem : DataMem) (base : Int64) (offset : Nat)
    (site : offset ∈ [280,283,308]) (code : BytesAt mem base.toBitVec readerPutTextBytes) :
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
  rcases site with rfl | rfl | rfl <;> rfl

/-- The existing DIV decoder rejects the same four current instruction sites. -/
theorem text_extra_divide_rejected (mem : DataMem) (base : Int64) (offset : Nat)
    (site : offset ∈ [280,283,308]) (code : BytesAt mem base.toBitVec readerPutTextBytes) :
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
  rcases site with rfl | rfl | rfl <;> rfl

/-- The whole-string decoder also rejects each newly modeled error-helper site. -/
theorem text_extra_string_rejected (mem : DataMem) (base : Int64) (offset : Nat)
    (site : offset ∈ [280,283,308]) (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeStringScalar mem (base+Int64.ofNat offset)=none := by
  change fetchAuxWith decodeStringScalar
    (fun index => mem.get? ((base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (base+Int64.ofNat offset) 15 []=none
  rw [fetchAuxWith_read_congr decodeStringScalar _ (fun index => (readerPutTextBytes.drop offset)[index]?)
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
  rcases site with rfl | rfl | rfl <;> rfl

theorem text_extra_error_rejected (mem : DataMem) (base : Int64) (offset : Nat)
    (site : offset ∈ [280,283,308]) (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+Int64.ofNat offset)=none := by
  change fetchAuxWith decodeErrorScalar
    (fun index => mem.get? ((base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (base+Int64.ofNat offset) 15 []=none
  rw [fetchAuxWith_read_congr decodeErrorScalar _ (fun index => (readerPutTextBytes.drop offset)[index]?)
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
  rcases site with rfl | rfl | rfl <;> rfl

theorem text_extra_fallback (data : MachineData)
    (base : Int64) (offset : Nat) (site : offset ∈ [280,283,308])
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+Int64.ofNat offset⟩=
      stepWith (fetchWith decodeTextLogic) ⟨data,base+Int64.ofNat offset⟩ := by
  have scalar := text_extra_scalar_rejected data.dmem base offset site code
  have division := text_extra_divide_rejected data.dmem base offset site code
  have bounded : offset < readerPutTextBytes.length := by
    change offset < 447
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
    omega
  have first : data.dmem.get? (base+Int64.ofNat offset).toBitVec=some readerPutTextBytes[offset]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] using code offset bounded
  have noSyscall : Syscall.fetch data.dmem (base+Int64.ofNat offset)=false := by
    unfold Syscall.fetch
    rw [first]
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
    rcases site with rfl | rfl | rfl <;> rfl
  have scalarEngine : stepFillUsing fetchFillScalar ⟨data,base+Int64.ofNat offset⟩=
      stepWith fetchFillScalar ⟨data,base+Int64.ofNat offset⟩ := by
    apply step_fill_using_scalar
    all_goals
      rw [first]
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
      rcases site with rfl | rfl | rfl <;> decide
  have ordinary : stepReader ⟨data,base+Int64.ofNat offset⟩=.unimplemented "unsupported instruction bytes" := by
    simp only [stepReader,scalar,division,scalarEngine,stepWith]
  have rejected := text_extra_string_rejected data.dmem base offset site code
  have original : stringCpu ⟨data,base+Int64.ofNat offset⟩=
      some (.unimplemented "unsupported instruction bytes") := by
    simp only [stringCpu,scalarFallbackCpu,kernelCpu,scalar,division,noSyscall,
      Bool.false_eq_true,↓reduceIte,ordinary,stepWith,rejected]
  have extra := text_extra_error_rejected data.dmem base offset site code
  have originalError : errorCpu ⟨data,base+Int64.ofNat offset⟩=
      some (.unimplemented "unsupported instruction bytes") := by
    simp only [errorCpu,unsupportedFallbackCpu,original,stepWith,extra]
  have oldReset : spanResetFetch data.dmem (base+Int64.ofNat offset)=false := by
    unfold spanResetFetch
    rw [first]
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
    rcases site with rfl | rfl | rfl <;> rfl
  have newBit : textBitTestFetch data.dmem (base+Int64.ofNat offset)=false := by
    unfold textBitTestFetch
    rw [first]
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
    rcases site with rfl | rfl | rfl <;> rfl
  have previous : spanErrorCpu ⟨data,base+Int64.ofNat offset⟩=
      some (.unimplemented "unsupported span bit-reset bytes") := by
    simp only [spanErrorCpu,unsupportedFallbackCpu,originalError,spanErrorFallback,
      oldReset,Bool.false_eq_true,↓reduceIte]
  unfold optionalCpuEngine textCpu
  rw [unsupportedFallbackCpu,previous]
  change textFallback ⟨data,base+Int64.ofNat offset⟩=
      stepWith (fetchWith decodeTextLogic) ⟨data,base+Int64.ofNat offset⟩
  unfold textFallback
  rw [newBit]
  rfl

theorem text_extra_cpu_280 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+280⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))⟩ ⟨data,base+280⟩ := by
  have fallback := text_extra_fallback data base 280 (by decide) code
  have current : Int64.ofNat 280=(280 : Int64) := by rfl
  rw [current] at fallback
  rw [fallback]
  simp only [stepWith,text_native_fetch_280 data.dmem base code]

theorem text_extra_cpu_283 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+283⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.or (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 (-64)))))⟩ ⟨data,base+283⟩ := by
  have fallback := text_extra_fallback data base 283 (by decide) code
  have current : Int64.ofNat 283=(283 : Int64) := by rfl
  rw [current] at fallback
  rw [fallback]
  simp only [stepWith,text_native_fetch_283 data.dmem base code]

theorem text_extra_cpu_308 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+308⟩=
      instruction ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.or (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 (-128)))))⟩ ⟨data,base+308⟩ := by
  have fallback := text_extra_fallback data base 308 (by decide) code
  have current : Int64.ofNat 308=(308 : Int64) := by rfl
  rw [current] at fallback
  rw [fallback]
  simp only [stepWith,text_native_fetch_308 data.dmem base code]

end Mochi.Machine.Mread
