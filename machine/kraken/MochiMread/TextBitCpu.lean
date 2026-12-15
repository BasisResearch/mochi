import MochiMread.TextCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

theorem text_bit_scalar_rejected (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchFillScalar mem (base+Int64.ofNat 6)=none := by
  change fetchAuxWith decodeFillScalar
    (fun index => mem.get? ((base+Int64.ofNat 6).toBitVec+BitVec.ofNat 64 index)) (base+Int64.ofNat 6) 15 []=none
  rw [fetchAuxWith_read_congr decodeFillScalar _
    (fun index => (readerPutTextBytes.drop 6)[index]?) (base+Int64.ofNat 6) 15 [] (by
      intro index small
      have bounded : 6+index<readerPutTextBytes.length := by
        change index<15 at small
        change 6+index<447
        omega
      have selected := code (6+index) bounded
      have address : (base+Int64.ofNat 6).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (6+index) := by
        simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,
        getElem!_pos readerPutTextBytes (6+index) bounded])]
  rfl

theorem text_bit_divide_rejected (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    divide64Fetch mem (base+Int64.ofNat 6)=none := by
  change divide64FetchAux
    (fun index => mem.get? ((base+Int64.ofNat 6).toBitVec+BitVec.ofNat 64 index)) 15 []=none
  rw [divide64_fetch_read_congr _ (fun index => (readerPutTextBytes.drop 6)[index]?) 15 [] (by
    intro index small
    have bounded : 6+index<readerPutTextBytes.length := by
        change index<15 at small
        change 6+index<447
        omega
    have selected := code (6+index) bounded
    have address : (base+Int64.ofNat 6).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (6+index) := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,
      getElem!_pos readerPutTextBytes (6+index) bounded])]
  rfl

theorem text_bit_string_rejected (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeStringScalar mem (base+Int64.ofNat 6)=none := by
  change fetchAuxWith decodeStringScalar
    (fun index => mem.get? ((base+Int64.ofNat 6).toBitVec+BitVec.ofNat 64 index)) (base+Int64.ofNat 6) 15 []=none
  rw [fetchAuxWith_read_congr decodeStringScalar _
    (fun index => (readerPutTextBytes.drop 6)[index]?) (base+Int64.ofNat 6) 15 [] (by
      intro index small
      have bounded : 6+index<readerPutTextBytes.length := by
        change index<15 at small
        change 6+index<447
        omega
      have selected := code (6+index) bounded
      have address : (base+Int64.ofNat 6).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (6+index) := by
        simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,
        getElem!_pos readerPutTextBytes (6+index) bounded])]
  rfl

theorem text_bit_error_rejected (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+Int64.ofNat 6)=none := by
  change fetchAuxWith decodeErrorScalar
    (fun index => mem.get? ((base+Int64.ofNat 6).toBitVec+BitVec.ofNat 64 index)) (base+Int64.ofNat 6) 15 []=none
  rw [fetchAuxWith_read_congr decodeErrorScalar _
    (fun index => (readerPutTextBytes.drop 6)[index]?) (base+Int64.ofNat 6) 15 [] (by
      intro index small
      have bounded : 6+index<readerPutTextBytes.length := by
        change index<15 at small
        change 6+index<447
        omega
      have selected := code (6+index) bounded
      have address : (base+Int64.ofNat 6).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (6+index) := by
        simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,
        getElem!_pos readerPutTextBytes (6+index) bounded])]
  rfl

theorem text_bit_cpu (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes) :
    optionalCpuEngine textCpu ⟨data,base+Int64.ofNat 6⟩=textBitTestInstruction ⟨data,base+Int64.ofNat 6⟩ := by
  have scalar := text_bit_scalar_rejected data.dmem base code
  have division := text_bit_divide_rejected data.dmem base code
  have first : data.dmem.get? (base+Int64.ofNat 6).toBitVec=some readerPutTextBytes[6]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] using code 6 (by decide)
  change data.dmem.get? (base+Int64.ofNat 6).toBitVec=some 0x48 at first
  have noSyscall : Syscall.fetch data.dmem (base+Int64.ofNat 6)=false := by
    unfold Syscall.fetch
    rw [first]
    rfl
  have scalarEngine : stepFillUsing fetchFillScalar ⟨data,base+Int64.ofNat 6⟩=
      stepWith fetchFillScalar ⟨data,base+Int64.ofNat 6⟩ := by
    apply step_fill_using_scalar
    all_goals rw [first]; decide
  have ordinary : stepReader ⟨data,base+Int64.ofNat 6⟩=.unimplemented "unsupported instruction bytes" := by
    simp only [stepReader,scalar,division,scalarEngine,stepWith]
  have kernel : kernelCpu ⟨data,base+Int64.ofNat 6⟩=
      some (.unimplemented "unsupported instruction bytes") := by
    simp only [kernelCpu,scalar,division,noSyscall,Bool.false_eq_true,↓reduceIte,ordinary]
  have string := text_bit_string_rejected data.dmem base code
  have extra := text_bit_error_rejected data.dmem base code
  have original : errorCpu ⟨data,base+Int64.ofNat 6⟩=
      some (.unimplemented "unsupported instruction bytes") := by
    simp only [errorCpu,unsupportedFallbackCpu,stringCpu,scalarFallbackCpu,kernel,stepWith,string,extra]
  have read (index : Nat) (small : index<5) :
      data.dmem.get? ((base+Int64.ofNat 6).toBitVec+BitVec.ofNat 64 index)=
        some readerPutTextBytes[6+index]! := by
    have selected := code (6+index) (by change 6+index<447; omega)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc] using selected
  have oldReset : spanResetFetch data.dmem (base+Int64.ofNat 6)=false := by
    simp only [spanResetFetch,first,read 1 (by decide),read 2 (by decide),read 3 (by decide)]
    rfl
  have previous : spanErrorCpu ⟨data,base+Int64.ofNat 6⟩=
      some (.unimplemented "unsupported span bit-reset bytes") := by
    simp only [spanErrorCpu,unsupportedFallbackCpu,original,spanErrorFallback,oldReset,
      Bool.false_eq_true,↓reduceIte]
  have selected : textBitTestFetch data.dmem (base+Int64.ofNat 6)=true := by
    simpa only [show Int64.ofNat 6=(6 : Int64) by rfl] using
      put_text_bit_test_fetch data.dmem base code
  unfold optionalCpuEngine textCpu
  rw [unsupportedFallbackCpu,previous]
  change textFallback ⟨data,base+Int64.ofNat 6⟩=textBitTestInstruction ⟨data,base+Int64.ofNat 6⟩
  unfold textFallback
  rw [selected]
  rfl

theorem text_bit_exec (data : MachineData) (base stop : Int64) (fuel : Nat)
    (post : MachineState → Prop) (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+6≠stop)
    (next : (textBitTestInstruction ⟨data,base+6⟩).All
      (runsWith (optionalCpuEngine textCpu) stop post fuel)) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+1) ⟨data,base+6⟩ := by
  apply runsWith_summary outside
  have selected : optionalCpuEngine textCpu ⟨data,base+6⟩=
      textBitTestInstruction ⟨data,base+6⟩ := by
    simpa only [show Int64.ofNat 6=(6 : Int64) by rfl] using text_bit_cpu data base code
  rw [selected]
  exact next

end Mochi.Machine.Mread
