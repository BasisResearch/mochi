import MochiMread.StringFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

theorem put_string_scalar_rejected_7 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) : fetchFillScalar mem (base+7)=none := by
  change fetchAuxWith decodeFillScalar (fun index => mem.get? ((base+7).toBitVec+BitVec.ofNat 64 index)) (base+7) 15 []=none
  rw [fetchAuxWith_read_congr decodeFillScalar _ (fun index => (putStringBytes.drop 7)[index]?) (base+7) 15 [] (by
    intro index small
    have bounded : 7+index < putStringBytes.length := by
      change index < 15 at small
      change 7+index < 148
      omega
    have selected := code (7+index) bounded
    have address : (base+7).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (7+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos putStringBytes (7+index) bounded])]
  rfl


theorem put_string_divide_rejected_7 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) : divide64Fetch mem (base+7)=none := by
  change divide64FetchAux (fun index => mem.get? ((base+7).toBitVec+BitVec.ofNat 64 index)) 15 []=none
  rw [divide64_fetch_read_congr _ (fun index => (putStringBytes.drop 7)[index]?) 15 [] (by
    intro index small
    have bounded : 7+index < putStringBytes.length := by
      change index < 15 at small
      change 7+index < 148
      omega
    have selected := code (7+index) bounded
    have address : (base+7).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (7+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos putStringBytes (7+index) bounded])]
  rfl


theorem put_string_fallback_test_7 (fallback : MachineState → Effects) (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) :
    optionalCpuEngine (scalarFallbackCpu fallback) ⟨data,base+7⟩=fallback ⟨data,base+7⟩ := by
  have scalar := put_string_scalar_rejected_7 data.dmem base code
  have division := put_string_divide_rejected_7 data.dmem base code
  have first : data.dmem.get? (base.toBitVec+7#64)=some 0x45 := by
    have byte := code 7 (by decide)
    change data.dmem.get? (base.toBitVec+7#64)=some 0x45 at byte
    exact byte
  have currentFirst : data.dmem.get? (base+7).toBitVec=some 0x45 := by
    simpa only [Int64.toBitVec_add,show (7 : Int64).toBitVec=7#64 by rfl] using first
  have noSyscall : Syscall.fetch data.dmem (base+7)=false := by
    unfold Syscall.fetch
    rw [currentFirst]
    rfl
  have scalarEngine : stepFillUsing fetchFillScalar ⟨data,base+7⟩=
      stepWith fetchFillScalar ⟨data,base+7⟩ := by
    apply step_fill_using_scalar
    · rw [currentFirst]
      decide
    · rw [currentFirst]
      decide
  have ordinary : stepReader ⟨data,base+7⟩=.unimplemented "unsupported instruction bytes" := by
    simp only [stepReader,scalar,division,scalarEngine,stepWith]
  simp only [optionalCpuEngine,scalarFallbackCpu,kernelCpu,scalar,division,noSyscall,
    Bool.false_eq_true,↓reduceIte,ordinary]

theorem put_string_scalar_rejected_74 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) : fetchFillScalar mem (base+74)=none := by
  change fetchAuxWith decodeFillScalar (fun index => mem.get? ((base+74).toBitVec+BitVec.ofNat 64 index)) (base+74) 15 []=none
  rw [fetchAuxWith_read_congr decodeFillScalar _ (fun index => (putStringBytes.drop 74)[index]?) (base+74) 15 [] (by
    intro index small
    have bounded : 74+index < putStringBytes.length := by
      change index < 15 at small
      change 74+index < 148
      omega
    have selected := code (74+index) bounded
    have address : (base+74).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (74+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos putStringBytes (74+index) bounded])]
  rfl


theorem put_string_divide_rejected_74 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) : divide64Fetch mem (base+74)=none := by
  change divide64FetchAux (fun index => mem.get? ((base+74).toBitVec+BitVec.ofNat 64 index)) 15 []=none
  rw [divide64_fetch_read_congr _ (fun index => (putStringBytes.drop 74)[index]?) 15 [] (by
    intro index small
    have bounded : 74+index < putStringBytes.length := by
      change index < 15 at small
      change 74+index < 148
      omega
    have selected := code (74+index) bounded
    have address : (base+74).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (74+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos putStringBytes (74+index) bounded])]
  rfl


theorem put_string_fallback_test_74 (fallback : MachineState → Effects) (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) :
    optionalCpuEngine (scalarFallbackCpu fallback) ⟨data,base+74⟩=fallback ⟨data,base+74⟩ := by
  have scalar := put_string_scalar_rejected_74 data.dmem base code
  have division := put_string_divide_rejected_74 data.dmem base code
  have first : data.dmem.get? (base.toBitVec+74#64)=some 0x45 := by
    have byte := code 74 (by decide)
    change data.dmem.get? (base.toBitVec+74#64)=some 0x45 at byte
    exact byte
  have currentFirst : data.dmem.get? (base+74).toBitVec=some 0x45 := by
    simpa only [Int64.toBitVec_add,show (74 : Int64).toBitVec=74#64 by rfl] using first
  have noSyscall : Syscall.fetch data.dmem (base+74)=false := by
    unfold Syscall.fetch
    rw [currentFirst]
    rfl
  have scalarEngine : stepFillUsing fetchFillScalar ⟨data,base+74⟩=
      stepWith fetchFillScalar ⟨data,base+74⟩ := by
    apply step_fill_using_scalar
    · rw [currentFirst]
      decide
    · rw [currentFirst]
      decide
  have ordinary : stepReader ⟨data,base+74⟩=.unimplemented "unsupported instruction bytes" := by
    simp only [stepReader,scalar,division,scalarEngine,stepWith]
  simp only [optionalCpuEngine,scalarFallbackCpu,kernelCpu,scalar,division,noSyscall,
    Bool.false_eq_true,↓reduceIte,ordinary]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_scalar_rejected_7
#print axioms Mochi.Machine.Mread.put_string_divide_rejected_7
#print axioms Mochi.Machine.Mread.put_string_fallback_test_7
#print axioms Mochi.Machine.Mread.put_string_scalar_rejected_74
#print axioms Mochi.Machine.Mread.put_string_divide_rejected_74
#print axioms Mochi.Machine.Mread.put_string_fallback_test_74
