import MochiMread.RowsArithmetic

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem rows_prepare_long_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64) (size payload : UInt64)
    (capacity : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,13,16,21,25] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (long : 16 ≤ size.toNat)
    (computed : UInt64.ofBitVec (size.toBitVec >>> 3)-2=capacity)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rcx := data.regs.rsi,rdx := capacity,rdi := payload,rsi := 8} →
      runsWith execute stop post fuel ⟨current,base+29⟩) :
    runsWith execute stop post (fuel+8) ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide)) (rows_fetch_size base code) ?_
  simp_mmap_at
  simp only [sizeWord,Effects.All]
  have nativeSize : UInt64.ofBitVec (BitVec.ofInt 64 (size.toNat : Int))=size := by simp
  rw [nativeSize]
  refine runsWith_reader_scalar_step executor (outside 4 (by decide)) (rows_fetch_width base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 7 (by decide)) (rows_fetch_compare base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 11 (by decide)) (rows_fetch_short_branch base code) ?_
  simp_mmap_at
  have notLow : ¬size.toNat < 15 := by omega
  have notEqual : ¬size.toBitVec-15#64=0#64 := by
    rw [bv_sub_zero_nat]
    simp only [UInt64.toNat_toBitVec,show (15#64).toNat=15 by rfl]
    omega
  simp only [notLow,notEqual,or_self,↓reduceIte,Effects.All,show (11+2 : Int64)=13 by rfl]
  refine runsWith_reader_scalar_step executor (outside 13 (by decide)) (rows_fetch_payload base code) ?_
  simp_mmap_at
  simp only [pointerWord,Effects.All]
  have nativePayload : UInt64.ofBitVec (BitVec.ofInt 64 (payload.toNat : Int))=payload := by simp
  rw [nativePayload]
  refine runsWith_reader_scalar_step executor (outside 16 (by decide)) (rows_fetch_header_offset base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 21 (by decide)) (rows_fetch_capacity_shift base code) ?_
  simp_mmap_at
  intro auxiliaryFlag overflowFlag
  refine runsWith_reader_scalar_step executor (outside 25 (by decide)) (rows_fetch_capacity_subtract base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · simpa only [show ((3#64).take 8).toNat &&& 63=3 by decide,computed]

theorem rows_divide_continue_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : base+41 ≠ stop)
    (highZero : data.regs.rdx=0) (positive : 0 < data.regs.rcx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := (data.regs.rax.toNat/data.regs.rcx.toNat).toUInt64,rdx := (data.regs.rax.toNat%data.regs.rcx.toNat).toUInt64} →
      runsWith execute stop post fuel ⟨current,base+44⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+41⟩ := by
  refine runsWith_summary outside ?_
  rw [executor.divide data (base+41) ⟨3,.rcx⟩ (rows_scalar_divide_rejected base code)
    (rows_fetch_divide base code)]
  rw [divide64_low_dividend data (base+41) 3 .rcx highZero (by simpa only [Reg64s.get64,UInt64.toNat_toBitVec] using positive)]
  simp only [Effects.All,Reg64s.get64,UInt64.toNat_toBitVec]
  intro status
  simp only [Int64.add_assoc,show (41+Int64.ofNat 3 : Int64)=44 by rfl]
  apply resume
  · rfl
  · rfl
  · rfl

theorem rows_count_success_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : ∀ offset : Nat, offset ∈ [34,37,39,41,44] → base+.ofNat offset ≠ stop)
    (countValid : data.regs.rax.toNat ≤ data.regs.rdx.toNat)
    (positive : 0 < data.regs.rcx.toNat)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data (data.regs.rax.toNat/data.regs.rcx.toNat).toUInt64) 5
      ⟨data,base+34⟩ := by
  refine runsWith_reader_scalar_step executor (outside 34 (by decide)) (rows_fetch_count_compare base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 37 (by decide)) (rows_fetch_count_branch base code) ?_
  simp_mmap_at
  have guard : ¬data.regs.rdx.toNat < data.regs.rax.toNat := by omega
  simp only [guard,↓reduceIte,Effects.All,show (37+2 : Int64)=39 by rfl]
  refine runsWith_reader_scalar_step executor (outside 39 (by decide)) (rows_fetch_high_zero base code) ?_
  simp_mmap_at
  intro flag
  refine rows_divide_continue_exec execute executor _ base stop 1 _ code (outside 41 (by decide)) rfl positive ?_
  intro final memory vectors registers
  have codeAfter : BytesAt final.dmem base.toBitVec readerRowsBytes := by simpa only [memory] using code
  refine runsWith_reader_scalar_step executor (outside 44 (by decide)) (rows_fetch_quotient_return base codeAfter) ?_
  simp_mmap_at
  simp [memory,vectors,registers,returnWord,Effects.All,runsWith,U8Result]

theorem rows_word_continue_encoded_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (pc returnPC stop : Int64) (value returnValue : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem pc.toBitVec readWordBytes)
    (outside : pc ≠ stop ∧ pc+4 ≠ stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some returnValue)
    (encoded : BitVec.ofInt 64 returnValue=returnPC.toBitVec)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := UInt64.ofBitVec (BitVec.ofInt 64 value),rsp := data.regs.rsp+8} →
      runsWith execute stop post fuel ⟨current,returnPC⟩) :
    runsWith execute stop post (fuel+2) ⟨data,pc⟩ := by
  have load : fetchFillScalar data.dmem pc=some ⟨4,regular .W64 (.mov (reg .rax .W64)
      (.mem {base := some (.reg .rdi),idx := some ⟨.rsi,.W8⟩,disp := .int64 0}))⟩ := by
    change fetchWith decodeFillScalar data.dmem pc=_
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)
  have ret : fetchFillScalar data.dmem (pc+4)=some ⟨1,regular .W64 .ret⟩ := by
    exact fetchWith_of_loaded_at decodeFillScalar code 4 (by decide) (by rfl)
  refine runsWith_reader_scalar_step executor outside.1 load ?_
  simp_mmap_at
  simp only [readable,Effects.All]
  refine runsWith_reader_scalar_step executor outside.2 ret ?_
  simp_mmap_at
  simp only [returnWord,Effects.All]
  change runsWith execute stop post fuel ⟨_,Int64.ofBitVec (BitVec.ofInt 64 returnValue)⟩
  rw [encoded,Int64.ofBitVec_toBitVec]
  apply resume
  · rfl
  · rfl
  · rfl

theorem rows_call_continue_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : base+29 ≠ stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel
      ⟨nearCallData data (base+34),base-880⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+29⟩ := by
  have callCode : BytesAt data.dmem (base+29).toBitVec [0xe8,0x6e,0xfc,0xff,0xff] := by
    intro index small
    change index < 5 at small
    have selected := code (29+index) (by change 29+index < 56; omega)
    have address : (base+29).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (29+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    have cases : index=0 ∨ index=1 ∨ index=2 ∨ index=3 ∨ index=4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl
  have fetched := rows_fetch_call base code
  have standard := rel32_call_fetchF (base+29) 0x6e 0xfc 0xff 0xff callCode
  refine near_call_continue execute data (base+29) (base-880) stop 0x6e 0xfc 0xff 0xff old fuel post
    ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+29) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-880=base+(-880)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (29+5 : Int64)=34 by rfl] using resume

theorem reader_rows_long_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerRowsBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 56 → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat) (positive : 0 < data.regs.rsi.toNat)
    (countValid : count.toNat ≤ (size.toNat-16)/8)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop
      (U8Result {data with dmem := (nearCallData data (base+34)).dmem}
        (count.toNat/data.regs.rsi.toNat).toUInt64) 16 ⟨data,base⟩ := by
  let capacity := UInt64.ofBitVec (size.toBitVec >>> 3)-2
  let post := U8Result {data with dmem := (nearCallData data (base+34)).dmem}
    (count.toNat/data.regs.rsi.toNat).toUInt64
  refine rows_prepare_long_exec execute executor data base stop size payload capacity 8 post code ?_ sizeWord pointerWord long rfl ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · intro prepared memory vectors registers
    have codePrepared : BytesAt prepared.dmem base.toBitVec readerRowsBytes := by
      simpa only [memory] using code
    have stack : prepared.regs.rsp=data.regs.rsp := by rw [registers]
    refine rows_call_continue_exec execute executor prepared base stop old 7 post codePrepared (outside 29 (by decide))
      (by simpa only [memory,stack] using slot) ?_
    let called := nearCallData prepared (base+34)
    have frame : ∀ address, owned address → called.dmem.get? address=prepared.dmem.get? address :=
      nearCallData_memory owned prepared (base+34) (by simpa only [stack] using disjoint)
    have frameInitial : ∀ address, owned address → called.dmem.get? address=data.dmem.get? address := by
      simpa only [memory] using frame
    obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC prepared (base+34)
    refine rows_word_continue_encoded_exec execute executor called (base-880) (base+34) stop (count.toNat : Int) returnValue 5 post
      (bytesAt_frame frameInitial helperOwned helperCode) helperOutside ?_ returnLoaded encoded ?_
    · have position : called.regs.rdi.toBitVec+called.regs.rsi.toBitVec=payload.toBitVec+8#64 := by
        simp only [called,nearCallData,eqCallData,registers]
        rfl
      rw [position,loadInt_frame _ 8 frameInitial headerOwned]
      exact headerWord
    · intro readData readMemory readVectors readRegisters
      have readStack : readData.regs.rsp=data.regs.rsp := by
        rw [readRegisters]
        simp only [called,nearCallData,eqCallData,stack,UInt64.sub_add_cancel]
      have countRead : readData.regs.rax=count := by
        rw [readRegisters]
        simp
      have widthRead : readData.regs.rcx=data.regs.rsi := by
        rw [readRegisters]
        simp only [called,nearCallData,eqCallData,registers]
      have capacityRead : readData.regs.rdx=capacity := by
        rw [readRegisters]
        simp only [called,nearCallData,eqCallData,registers]
      have codeRead : BytesAt readData.dmem base.toBitVec readerRowsBytes := by
        rw [readMemory]
        exact bytesAt_frame frameInitial codeOwned code
      have returnRead : Mem.loadInt readData.dmem readData.regs.rsp.toBitVec 8=some stop.toInt := by
        rw [readStack,readMemory,loadInt_frame _ 8 frameInitial stackOwned]
        exact returnWord
      apply runsWith_post_mono (h := rows_count_success_exec execute executor readData base stop codeRead ?_
        (by simpa only [countRead,capacityRead,capacity,rows_capacity_value size long] using countValid)
        (by simpa only [widthRead] using positive) returnRead)
      · intro final result
        rcases result with ⟨value,finalMemory,finalVectors,finalStack,rbx,rbp,r12,r13,r14,r15⟩
        change U8Result {data with dmem := (nearCallData data (base+34)).dmem}
          (count.toNat/data.regs.rsi.toNat).toUInt64 final
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · simpa only [countRead,widthRead] using value
        · rw [finalMemory,readMemory]
          simp only [called,nearCallData,eqCallData,Int64.sub_add_cancel,memory,stack]
        · rw [finalVectors,readVectors]
          exact vectors
        · simpa only [readStack] using finalStack
        · simpa only [readRegisters,called,nearCallData,eqCallData,registers] using rbx
        · simpa only [readRegisters,called,nearCallData,eqCallData,registers] using rbp
        · simpa only [readRegisters,called,nearCallData,eqCallData,registers] using r12
        · simpa only [readRegisters,called,nearCallData,eqCallData,registers] using r13
        · simpa only [readRegisters,called,nearCallData,eqCallData,registers] using r14
        · simpa only [readRegisters,called,nearCallData,eqCallData,registers] using r15
      · intro offset member
        apply outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega

theorem reader_rows_short_runs_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64) (size : UInt64)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,48,50] → base+.ofNat offset ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (short : size.toNat ≤ 15)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data 0) 6 ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide)) (rows_fetch_size base code) ?_
  simp_mmap_at
  simp only [sizeWord,Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (size.toNat : Int))=size := by
    simp
  rw [native]
  refine runsWith_reader_scalar_step executor (outside 4 (by decide)) (rows_fetch_width base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 7 (by decide)) (rows_fetch_compare base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 11 (by decide)) (rows_fetch_short_branch base code) ?_
  simp_mmap_at
  have equal : size.toBitVec-15#64=0#64 ↔ size.toNat=15 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : size.toNat < 15 ∨ size.toBitVec-15#64=0#64 := by
    rw [equal]
    omega
  simp only [guard,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 48 (by decide)) (rows_fetch_short_zero base code) ?_
  simp_mmap_at
  intro flag
  refine runsWith_reader_scalar_step executor (outside 50 (by decide)) (rows_fetch_short_return base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

theorem reader_rows_refines_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes output : ByteArray) (payload : UInt64) (old : Int)
    (mapped : MappedBuffer data.dmem data.regs.rdi payload bytes)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerRowsBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 56 → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (positive : 0 < data.regs.rsi.toNat)
    (countValid : Mochi.Disk.rdU64 bytes 8 ≤ if bytes.size < 16 then 0 else (bytes.size-16)/8)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (fun final => ∃ result : Nat,
      (Mochi.Disk.R2.Read.rows bytes data.regs.rsi.toNat).run output=(Except.ok result,output) ∧
      U8Result {data with dmem := if 16 ≤ bytes.size then (nearCallData data (base+34)).dmem else data.dmem}
        result.toUInt64 final) 16 ⟨data,base⟩ := by
  have sizeExact : bytes.size.toUInt64.toNat=bytes.size := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    have bound := mapped.lengthBound
    omega
  by_cases long : 16 ≤ bytes.size
  · let count := (Mochi.Disk.rdU64 bytes 8).toUInt64
    have countExact : count.toNat=Mochi.Disk.rdU64 bytes 8 := by
      change (Mochi.Disk.rdU64 bytes 8).toUInt64.toNat=_
      rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (rdU64_bound bytes 8)
    apply runsWith_post_mono (h := reader_rows_long_exec execute executor owned data base stop bytes.size.toUInt64 payload count old
      code helperCode codeOwned helperOwned headerOwned stackOwned disjoint outside helperOutside
      (by simpa only [sizeExact] using mapped.sizeWord) mapped.pointerWord
      (by simpa only [countExact] using mapped.load_word 8 (by omega))
      (by omega) positive (by simpa only [countExact,sizeExact,show ¬bytes.size < 16 by omega,↓reduceIte] using countValid)
      slot returnWord)
    intro final result
    refine ⟨Mochi.Disk.rdU64 bytes 8/data.regs.rsi.toNat,rows_valid_spec bytes output data.regs.rsi.toNat countValid,?_⟩
    simpa only [long,↓reduceIte,countExact] using result
  · have short : bytes.size ≤ 15 := by omega
    apply runsWith_fuel_mono (n := 6) (by decide)
    apply runsWith_post_mono (h := reader_rows_short_runs_exec execute executor data base stop bytes.size.toUInt64 code
      (by intro offset member; apply outside; simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega)
      (by simpa only [sizeExact] using mapped.sizeWord) (by omega) returnWord)
    intro final result
    refine ⟨0,rows_short_spec bytes output data.regs.rsi.toNat short,?_⟩
    simpa [long,U8Result] using result

theorem rows_count_damaged_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : base+34 ≠ stop ∧ base+37 ≠ stop)
    (badCount : data.regs.rdx.toNat < data.regs.rax.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel ⟨current,base+51⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+34⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (rows_fetch_count_compare base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (rows_fetch_count_branch base code) ?_
  simp_mmap_at
  simp only [badCount,↓reduceIte,Effects.All]
  apply resume
  · rfl
  · rfl
  · rfl

theorem rows_damage_call_continue_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (outside : base+51 ≠ stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel
      ⟨nearCallData data (base+56),base-80⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+51⟩ := by
  have callCode : BytesAt data.dmem (base+51).toBitVec [0xe8,0x78,0xff,0xff,0xff] := by
    intro index small
    change index < 5 at small
    have selected := code (51+index) (by change 51+index < 56; omega)
    have address : (base+51).toBitVec+BitVec.ofNat 64 index=
        base.toBitVec+BitVec.ofNat 64 (51+index) := by
      simp [BitVec.ofNat_add,BitVec.add_assoc]
    rw [address,selected]
    have cases : index=0 ∨ index=1 ∨ index=2 ∨ index=3 ∨ index=4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl
  have fetched := rows_fetch_damage_call base code
  have standard := rel32_call_fetchF (base+51) 0x78 0xff 0xff 0xff callCode
  refine near_call_continue execute data (base+51) (base-80) stop 0x78 0xff 0xff 0xff old fuel post
    ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+51) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-80=base+(-80)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (51+5 : Int64)=56 by rfl] using resume

theorem rows_header_continue_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,13,16,21,25,29] → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(nearCallData data (base+34)).dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := count,rcx := data.regs.rsi,rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,rdi := payload,rsi := 8} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+34⟩) :
    runsWith execute stop post (fuel+11) ⟨data,base⟩ := by
  apply runsWith_fuel_mono (n := (fuel+3)+8) (by omega)
  refine rows_prepare_long_exec execute executor data base stop size payload (UInt64.ofBitVec (size.toBitVec >>> 3)-2)
    (fuel+3) post code ?_ sizeWord pointerWord long rfl ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro prepared memory vectors registers
    have stack : prepared.regs.rsp=data.regs.rsp := by rw [registers]
    refine rows_call_continue_exec execute executor prepared base stop old (fuel+2) post
      (by simpa only [memory] using code) (outside 29 (by decide))
      (by simpa only [memory,stack] using slot) ?_
    let called := nearCallData prepared (base+34)
    have frame : ∀ address, owned address → called.dmem.get? address=data.dmem.get? address := by
      have frame := nearCallData_memory owned prepared (base+34) (by simpa only [stack] using disjoint)
      simpa only [memory] using frame
    obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC prepared (base+34)
    refine rows_word_continue_encoded_exec execute executor called (base-880) (base+34) stop (count.toNat : Int) returnValue fuel post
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

theorem rows_bad_header_continue_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerRowsBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,13,16,21,25,29,34,37] → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat) (invalid : (size.toNat-16)/8 < count.toNat)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(nearCallData data (base+34)).dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := count,rcx := data.regs.rsi,rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,rdi := payload,rsi := 8} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+51⟩) :
    runsWith execute stop post (fuel+13) ⟨data,base⟩ := by
  apply runsWith_fuel_mono (n := (fuel+2)+11) (by omega)
  refine rows_header_continue_exec execute executor owned data base stop size payload count old (fuel+2) post code helperCode
    helperOwned headerOwned disjoint ?_ helperOutside sizeWord pointerWord headerWord long slot ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro readData memory vectors registers frame
    refine rows_count_damaged_exec execute executor readData base stop fuel post (bytesAt_frame frame codeOwned code)
      ⟨outside 34 (by decide),outside 37 (by decide)⟩ ?_ ?_
    · rw [registers,rows_capacity_value size long]
      exact invalid
    · intro failed failedMemory failedVectors failedRegisters
      apply resume failed
      · exact failedMemory.trans memory
      · exact failedVectors.trans vectors
      · rw [failedRegisters]
        exact registers
      · simpa only [failedMemory] using frame

theorem rows_bad_header_called_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (size payload count : UInt64) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerRowsBytes)
    (helperCode : BytesAt data.dmem (base-880).toBitVec readWordBytes)
    (codeOwned : ∀ offset, offset < readerRowsBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (helperOwned : ∀ offset, offset < readWordBytes.length → owned ((base-880).toBitVec+BitVec.ofNat 64 offset))
    (headerOwned : ∀ offset, offset < 8 → owned (payload.toBitVec+8#64+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,11,13,16,21,25,29,34,37,51] → base+.ofNat offset ≠ stop)
    (helperOutside : base-880 ≠ stop ∧ (base-880)+4 ≠ stop)
    (sizeWord : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem data.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (headerWord : Mem.loadInt data.dmem (payload.toBitVec+8#64) 8=some (count.toNat : Int))
    (long : 16 ≤ size.toNat) (invalid : (size.toNat-16)/8 < count.toNat)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=(nearCallData data (base+34)).dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := count,rcx := data.regs.rsi,rdx := UInt64.ofBitVec (size.toBitVec >>> 3)-2,rdi := payload,rsi := 8} →
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      runsWith execute stop post fuel ⟨nearCallData current (base+56),base-80⟩) :
    runsWith execute stop post (fuel+14) ⟨data,base⟩ := by
  apply runsWith_fuel_mono (n := (fuel+1)+13) (by omega)
  refine rows_bad_header_continue_exec execute executor owned data base stop size payload count old (fuel+1) post code
    helperCode codeOwned helperOwned headerOwned disjoint ?_ helperOutside sizeWord pointerWord
    headerWord long invalid slot ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro current memory vectors registers frame
    have stack : current.regs.rsp=data.regs.rsp := by rw [registers]
    obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC data (base+34)
    have pushedStack : (nearCallData data (base+34)).regs.rsp.toBitVec=
        data.regs.rsp.toBitVec-8#64 := by rfl
    have currentSlot : Mem.loadInt current.dmem (current.regs.rsp.toBitVec-8#64) 8=some returnValue := by
      rw [memory,stack]
      simpa only [pushedStack] using returnLoaded
    exact rows_damage_call_continue_exec execute executor current base stop returnValue fuel post (bytesAt_frame frame codeOwned code)
      (outside 51 (by decide)) currentSlot (resume current memory vectors registers frame)

end Mochi.Machine.Mread
