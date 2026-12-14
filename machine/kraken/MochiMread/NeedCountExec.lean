import MochiMread.NeedCountCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith

theorem need_count_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64) (size payload : UInt64)
    (capacity : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,13,18,22] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (long : 16 ≤ size.toNat)
    (computed : UInt64.ofBitVec (size.toBitVec >>> 3)-2=capacity)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := capacity,rdi := payload,rsi := 8} →
      runsWith execute stop post fuel ⟨current,base+26⟩) :
    runsWith execute stop post (fuel+7) ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide)) (need_count_fetch_0 base code) ?_
  simp_mmap_at
  simp only [sizeWord,Effects.All]
  have nativeSize : UInt64.ofBitVec (BitVec.ofInt 64 (size.toNat : Int))=size := by simp
  rw [nativeSize]
  refine runsWith_reader_scalar_step executor (outside 4 (by decide)) (need_count_fetch_4 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 8 (by decide)) (need_count_fetch_8 base code) ?_
  simp_mmap_at
  have notLow : ¬size.toNat < 15 := by omega
  have notEqual : ¬size.toBitVec-15#64=0#64 := by
    rw [bv_sub_zero_nat]
    simp only [UInt64.toNat_toBitVec,show (15#64).toNat=15 by rfl]
    omega
  simp only [notLow,notEqual,or_self,↓reduceIte,Effects.All,show (8+2 : Int64)=10 by rfl]
  refine runsWith_reader_scalar_step executor (outside 10 (by decide)) (need_count_fetch_10 base code) ?_
  simp_mmap_at
  simp only [pointerWord,Effects.All]
  have nativePayload : UInt64.ofBitVec (BitVec.ofInt 64 (payload.toNat : Int))=payload := by simp
  rw [nativePayload]
  refine runsWith_reader_scalar_step executor (outside 13 (by decide)) (need_count_fetch_13 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 18 (by decide)) (need_count_fetch_18 base code) ?_
  simp_mmap_at
  intro auxiliaryFlag overflowFlag
  refine runsWith_reader_scalar_step executor (outside 22 (by decide)) (need_count_fetch_22 base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · simpa only [show ((3#64).take 8).toNat &&& 63=3 by decide,computed]

theorem need_count_call_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (outside : base+26 ≠ stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel
      ⟨nearCallData data (base+31),base-832⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+26⟩ := by
  have callCode : BytesAt data.dmem (base+26).toBitVec [0xe8,0xa1,0xfc,0xff,0xff] := by
    intro index small
    change index < 5 at small
    have selected := code (26+index) (by change 26+index < 42; omega)
    have address : (base+26).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (26+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    have cases : index=0 ∨ index=1 ∨ index=2 ∨ index=3 ∨ index=4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl
  have fetched := need_count_fetch_26 base code
  have standard := rel32_call_fetchF (base+26) 0xa1 0xfc 0xff 0xff callCode
  refine near_call_continue execute data (base+26) (base-832) stop 0xa1 0xfc 0xff 0xff old fuel post
    ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+26) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-832=base+(-832)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (26+5 : Int64)=31 by rfl] using resume

theorem need_count_header_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (helperCode : BytesAt data.dmem (base-832).toBitVec readWordBytes)
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-832).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,13,18,22,26] → base+.ofNat offset ≠ stop)
    (helperOutside : base-832 ≠ stop ∧ (base-832)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(nearCallData data (base+31)).dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := count,rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,rdi := payload,rsi := 8} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+31⟩) :
    runsWith execute stop post (fuel+10) ⟨data,base⟩ := by
  apply runsWith_fuel_mono (n := (fuel+3)+7) (by omega)
  refine need_count_prepare_exec execute executor data base stop size payload (UInt64.ofBitVec (size.toBitVec >>> 3)-2)
    (fuel+3) post code ?_ sizeWord pointerWord long rfl ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro prepared memory vectors registers
    have stack : prepared.regs.rsp=data.regs.rsp := by rw [registers]
    refine need_count_call_exec execute executor prepared base stop old (fuel+2) post
      (by simpa only [memory] using code) (outside 26 (by decide))
      (by simpa only [memory,stack] using slot) ?_
    let called := nearCallData prepared (base+31)
    have frame : ∀ address, owned address → called.dmem.get? address=data.dmem.get? address := by
      have frame := nearCallData_memory owned prepared (base+31) (by simpa only [stack] using disjoint)
      simpa only [memory] using frame
    obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC prepared (base+31)
    refine rows_word_continue_encoded_exec execute executor called (base-832) (base+31) stop (count.toNat : Int) returnValue fuel post
      (bytesAt_frame frame helperOwned helperCode) helperOutside ?_ returnLoaded encoded ?_
    · have position : called.regs.rdi.toBitVec+called.regs.rsi.toBitVec=payload.toBitVec+8#64 := by
        simp only [called,nearCallData,eqCallData,registers]
        rfl
      rw [position,loadInt_frame _ 8 frame headerOwned]
      exact headerWord
    · intro readData readMemory readVectors readRegisters
      apply resume readData
      · rw [readMemory]
        simp only [called,nearCallData,eqCallData,Int64.sub_add_cancel,memory,stack]
      · rw [readVectors]
        exact vectors
      · have nativeCount : UInt64.ofBitVec (BitVec.ofInt 64 (count.toNat : Int))=count := by simp
        rw [readRegisters]
        simp only [called,nearCallData,eqCallData,registers,UInt64.sub_add_cancel,nativeCount]
      · simpa only [readMemory] using frame

theorem need_count_damaged_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (outside : base+31 ≠ stop ∧ base+34 ≠ stop)
    (badCount : data.regs.rdx.toNat < data.regs.rax.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel ⟨current,base+37⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+31⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (need_count_fetch_31 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (need_count_fetch_34 base code) ?_
  simp_mmap_at
  simp only [badCount,↓reduceIte,Effects.All]
  apply resume
  · rfl
  · rfl
  · rfl

theorem need_count_damage_call_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (outside : base+37 ≠ stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel
      ⟨nearCallData data (base+42),base-32⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+37⟩ := by
  have callCode : BytesAt data.dmem (base+37).toBitVec [0xe8,0xb6,0xff,0xff,0xff] := by
    intro index small
    change index < 5 at small
    have selected := code (37+index) (by change 37+index < 42; omega)
    have address : (base+37).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (37+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    have cases : index=0 ∨ index=1 ∨ index=2 ∨ index=3 ∨ index=4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl
  have fetched := need_count_fetch_37 base code
  have standard := rel32_call_fetchF (base+37) 0xb6 0xff 0xff 0xff callCode
  refine near_call_continue execute data (base+37) (base-32) stop 0xb6 0xff 0xff 0xff old fuel post
    ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+37) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-32=base+(-32)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (37+5 : Int64)=42 by rfl] using resume

theorem need_count_bad_header_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (helperCode : BytesAt data.dmem (base-832).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerNeedCountBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-832).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,13,18,22,26,31,34] → base+.ofNat offset ≠ stop)
    (helperOutside : base-832 ≠ stop ∧ (base-832)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat) (invalid : (size.toNat-16)/8 < count.toNat)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(nearCallData data (base+31)).dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := count,rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,rdi := payload,rsi := 8} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+37⟩) :
    runsWith execute stop post (fuel+12) ⟨data,base⟩ := by
  apply runsWith_fuel_mono (n := (fuel+2)+10) (by omega)
  refine need_count_header_exec execute executor owned data base stop size payload count old (fuel+2) post code helperCode
    helperOwned headerOwned disjoint ?_ helperOutside sizeWord pointerWord headerWord long slot ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro readData memory vectors registers frame
    refine need_count_damaged_exec execute executor readData base stop fuel post (bytesAt_frame frame codeOwned code)
      ⟨outside 31 (by decide),outside 34 (by decide)⟩ ?_ ?_
    · rw [registers,rows_capacity_value size long]
      exact invalid
    · intro failed failedMemory failedVectors failedRegisters
      apply resume failed
      · exact failedMemory.trans memory
      · exact failedVectors.trans vectors
      · rw [failedRegisters]
        exact registers
      · simpa only [failedMemory] using frame

theorem need_count_bad_called_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerNeedCountBytes)
    (helperCode : BytesAt data.dmem (base-832).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerNeedCountBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-832).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,13,18,22,26,31,34,37] → base+.ofNat offset ≠ stop)
    (helperOutside : base-832 ≠ stop ∧ (base-832)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat) (invalid : (size.toNat-16)/8 < count.toNat)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(nearCallData data (base+31)).dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := count,rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,rdi := payload,rsi := 8} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨nearCallData current (base+42),base-32⟩) :
    runsWith execute stop post (fuel+13) ⟨data,base⟩ := by
  apply runsWith_fuel_mono (n := (fuel+1)+12) (by omega)
  refine need_count_bad_header_exec execute executor owned data base stop size payload count old (fuel+1) post code
    helperCode codeOwned helperOwned headerOwned disjoint ?_ helperOutside sizeWord pointerWord
    headerWord long invalid slot ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro current memory vectors registers frame
    have stack : current.regs.rsp=data.regs.rsp := by rw [registers]
    obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC data (base+31)
    have pushedStack : (nearCallData data (base+31)).regs.rsp.toBitVec=
        data.regs.rsp.toBitVec-8#64 := by rfl
    have currentSlot : Mem.loadInt current.dmem (current.regs.rsp.toBitVec-8#64) 8=some returnValue := by
      rw [memory,stack]
      simpa only [pushedStack] using returnLoaded
    exact need_count_damage_call_exec execute executor current base stop returnValue fuel post (bytesAt_frame frame codeOwned code)
      (outside 37 (by decide)) currentSlot (resume current memory vectors registers frame)

end Mochi.Machine.Mread
