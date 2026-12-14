import MochiMread.ErrorCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The old scalar decoder rejects each emitted register-stack or status-extension site. -/
theorem die3_extra_scalar_rejected (mem : DataMem) (base : Int64) (offset : Nat)
    (site : offset ∈ [0,8,11,137]) (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+Int64.ofNat offset)=none := by
  change fetchAuxWith decodeFillScalar
    (fun index => mem.get? ((base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (base+Int64.ofNat offset) 15 []=none
  rw [fetchAuxWith_read_congr decodeFillScalar _ (fun index => (readerDie3Bytes.drop offset)[index]?)
    (base+Int64.ofNat offset) 15 [] (by
      intro index small
      have bounded : offset+index < readerDie3Bytes.length := by
        change index < 15 at small
        change offset+index < 152
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
        omega
      have selected := code (offset+index) bounded
      have address : (base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (offset+index) := by
        simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos readerDie3Bytes (offset+index) bounded])]
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
  rcases site with rfl | rfl | rfl | rfl <;> rfl

/-- The existing DIV decoder rejects the same four current instruction sites. -/
theorem die3_extra_divide_rejected (mem : DataMem) (base : Int64) (offset : Nat)
    (site : offset ∈ [0,8,11,137]) (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    divide64Fetch mem (base+Int64.ofNat offset)=none := by
  change divide64FetchAux
    (fun index => mem.get? ((base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index)) 15 []=none
  rw [divide64_fetch_read_congr _ (fun index => (readerDie3Bytes.drop offset)[index]?) 15 [] (by
    intro index small
    have bounded : offset+index < readerDie3Bytes.length := by
      change index < 15 at small
      change offset+index < 152
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
      omega
    have selected := code (offset+index) bounded
    have address : (base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (offset+index) := by
      simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos readerDie3Bytes (offset+index) bounded])]
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
  rcases site with rfl | rfl | rfl | rfl <;> rfl

/-- The whole-string decoder also rejects each newly modeled error-helper site. -/
theorem die3_extra_string_rejected (mem : DataMem) (base : Int64) (offset : Nat)
    (site : offset ∈ [0,8,11,137]) (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeStringScalar mem (base+Int64.ofNat offset)=none := by
  change fetchAuxWith decodeStringScalar
    (fun index => mem.get? ((base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (base+Int64.ofNat offset) 15 []=none
  rw [fetchAuxWith_read_congr decodeStringScalar _ (fun index => (readerDie3Bytes.drop offset)[index]?)
    (base+Int64.ofNat offset) 15 [] (by
      intro index small
      have bounded : offset+index < readerDie3Bytes.length := by
        change index < 15 at small
        change offset+index < 152
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
        omega
      have selected := code (offset+index) bounded
      have address : (base+Int64.ofNat offset).toBitVec+BitVec.ofNat 64 index=
          base.toBitVec+BitVec.ofNat 64 (offset+index) := by
        simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
      rw [address,selected]
      rw [List.getElem?_drop,List.getElem?_eq_getElem bounded,getElem!_pos readerDie3Bytes (offset+index) bounded])]
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
  rcases site with rfl | rfl | rfl | rfl <;> rfl

/-- Current loaded bytes select the extra pinned Kraken effect at all four sites. -/
theorem die3_extra_fallback (data : MachineData)
    (base : Int64) (offset : Nat) (site : offset ∈ [0,8,11,137])
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes) :
    optionalCpuEngine errorCpu ⟨data,base+Int64.ofNat offset⟩=
      stepWith (fetchWith decodeErrorScalar) ⟨data,base+Int64.ofNat offset⟩ := by
  have scalar := die3_extra_scalar_rejected data.dmem base offset site code
  have division := die3_extra_divide_rejected data.dmem base offset site code
  have bounded : offset < readerDie3Bytes.length := by
    change offset < 152
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
    omega
  have first : data.dmem.get? (base+Int64.ofNat offset).toBitVec=some readerDie3Bytes[offset]! := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] using code offset bounded
  have noSyscall : Syscall.fetch data.dmem (base+Int64.ofNat offset)=false := by
    unfold Syscall.fetch
    rw [first]
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
    rcases site with rfl | rfl | rfl | rfl <;> rfl
  have scalarEngine : stepFillUsing fetchFillScalar ⟨data,base+Int64.ofNat offset⟩=
      stepWith fetchFillScalar ⟨data,base+Int64.ofNat offset⟩ := by
    apply step_fill_using_scalar
    all_goals
      rw [first]
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at site
      rcases site with rfl | rfl | rfl | rfl <;> decide
  have ordinary : stepReader ⟨data,base+Int64.ofNat offset⟩=.unimplemented "unsupported instruction bytes" := by
    simp only [stepReader,scalar,division,scalarEngine,stepWith]
  have rejected := die3_extra_string_rejected data.dmem base offset site code
  have original : stringCpu ⟨data,base+Int64.ofNat offset⟩=
      some (.unimplemented "unsupported instruction bytes") := by
    simp only [stringCpu,scalarFallbackCpu,kernelCpu,scalar,division,noSyscall,
      Bool.false_eq_true,↓reduceIte,ordinary,stepWith,rejected]
  simp only [errorCpu,optionalCpuEngine,unsupportedFallbackCpu,original]

end Mochi.Machine.Mread
