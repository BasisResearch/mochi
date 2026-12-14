import MochiMread.SpanErrorCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

theorem span_error_string_rejected (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchWith decodeStringScalar mem (base+Int64.ofNat 159)=none := by
  change fetchAuxWith decodeStringScalar
    (fun index => mem.get? ((base+Int64.ofNat 159).toBitVec+BitVec.ofNat 64 index)) (base+Int64.ofNat 159) 15 []=none
  rw [fetchAuxWith_read_congr decodeStringScalar _
    (fun index => (readerSpanBytes.drop 159)[index]?) (base+Int64.ofNat 159) 15 [] (by
      intro index small
      have bounded : 159+index<readerSpanBytes.length := by
        change index<15 at small
        change 159+index<189
        omega
      have selected := code (159+index) bounded
      have address : (base+Int64.ofNat 159).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (159+index) := by
        simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,
        getElem!_pos readerSpanBytes (159+index) bounded])]
  rfl

theorem span_error_extra_rejected (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchWith decodeErrorScalar mem (base+Int64.ofNat 159)=none := by
  change fetchAuxWith decodeErrorScalar
    (fun index => mem.get? ((base+Int64.ofNat 159).toBitVec+BitVec.ofNat 64 index)) (base+Int64.ofNat 159) 15 []=none
  rw [fetchAuxWith_read_congr decodeErrorScalar _
    (fun index => (readerSpanBytes.drop 159)[index]?) (base+Int64.ofNat 159) 15 [] (by
      intro index small
      have bounded : 159+index<readerSpanBytes.length := by
        change index<15 at small
        change 159+index<189
        omega
      have selected := code (159+index) bounded
      have address : (base+Int64.ofNat 159).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (159+index) := by
        simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,
        getElem!_pos readerSpanBytes (159+index) bounded])]
  rfl

theorem span_error_reset_cpu (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes) :
    optionalCpuEngine spanErrorCpu ⟨data,base+Int64.ofNat 159⟩=spanBitResetInstruction ⟨data,base+Int64.ofNat 159⟩ := by
  have scalar := span_reset_scalar_rejected data.dmem base code
  have division := span_reset_divide_rejected data.dmem base code
  have first : data.dmem.get? (base+Int64.ofNat 159).toBitVec=some readerSpanBytes[159]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] using code 159 (by decide)
  change data.dmem.get? (base+Int64.ofNat 159).toBitVec=some 0x48 at first
  have noSyscall : Syscall.fetch data.dmem (base+Int64.ofNat 159)=false := by
    unfold Syscall.fetch
    rw [first]
    rfl
  have scalarEngine : stepFillUsing fetchFillScalar ⟨data,base+Int64.ofNat 159⟩=
      stepWith fetchFillScalar ⟨data,base+Int64.ofNat 159⟩ := by
    apply step_fill_using_scalar
    all_goals rw [first]; decide
  have ordinary : stepReader ⟨data,base+Int64.ofNat 159⟩=.unimplemented "unsupported instruction bytes" := by
    simp only [stepReader,scalar,division,scalarEngine,stepWith]
  have kernel : kernelCpu ⟨data,base+Int64.ofNat 159⟩=
      some (.unimplemented "unsupported instruction bytes") := by
    simp only [kernelCpu,scalar,division,noSyscall,Bool.false_eq_true,↓reduceIte,ordinary]
  have string := span_error_string_rejected data.dmem base code
  have extra := span_error_extra_rejected data.dmem base code
  have original : errorCpu ⟨data,base+Int64.ofNat 159⟩=
      some (.unimplemented "unsupported instruction bytes") := by
    simp only [errorCpu,unsupportedFallbackCpu,stringCpu,scalarFallbackCpu,kernel,stepWith,string,extra]
  simp only [spanErrorCpu,unsupportedFallbackCpu,original,optionalCpuEngine,spanErrorFallback,
    span_reset_fetch _ _ code,↓reduceIte]

theorem span_error_reset_exec (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop) (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+Int64.ofNat 159≠stop)
    (next : (spanBitResetInstruction ⟨data,base+Int64.ofNat 159⟩).All
      (runsWith (optionalCpuEngine spanErrorCpu) stop post fuel)) :
    runsWith (optionalCpuEngine spanErrorCpu) stop post (fuel+1) ⟨data,base+Int64.ofNat 159⟩ := by
  apply runsWith_summary outside
  simpa only [span_error_reset_cpu data base code] using next

end Mochi.Machine.Mread
