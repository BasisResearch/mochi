import MochiMread.FlushEntry
import MochiMread.SyscallReturn

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The real TEST/JG sends positive signed write results to the retry update. -/
theorem flush_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : base+45 ≠ stop ∧ base+48 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat then 50 else 32)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+45⟩ := by
  have zero : data.regs.rax.toBitVec=0#64 ↔ data.regs.rax.toNat=0 := by
    constructor
    · intro equality
      exact congrArg BitVec.toNat equality
    · intro equality
      exact BitVec.eq_of_toNat_eq equality
  have sign : data.regs.rax.toBitVec.msb=true ↔ 2^63 ≤ data.regs.rax.toNat := by
    simp only [BitVec.msb_eq_decide,show 64-1=63 by rfl,decide_eq_true_eq]
    rfl
  refine runsWith_reader_scalar_step executor outside.1 (flush_scalar_fetch_45 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor outside.2 (flush_scalar_fetch_48 data.dmem base code) ?_
  simp_mmap_at
  by_cases noBytes : data.regs.rax.toNat=0
  · have bits := zero.mpr noBytes
    simp only [bits,BitVec.msb_zero,show (0#64==0#64)=true by rfl,↓reduceIte,Effects.All]
    have next := resume
    simp only [noBytes,true_or,↓reduceIte] at next
    exact next _ rfl rfl rfl
  · have nonzero : data.regs.rax.toBitVec ≠ 0#64 := by intro equal; exact noBytes (zero.mp equal)
    by_cases negative : 2^63 ≤ data.regs.rax.toNat
    · have msb := sign.mpr negative
      simp [nonzero,msb,Effects.All]
      have next := resume
      simp only [negative,or_true,↓reduceIte] at next
      exact next _ rfl rfl rfl
    · have msb : data.regs.rax.toBitVec.msb=false := by
        cases observed : data.regs.rax.toBitVec.msb
        · rfl
        · exact False.elim (negative (sign.mp observed))
      simp [nonzero,msb,Effects.All]
      have next := resume
      simp only [noBytes,negative,false_or,↓reduceIte] at next
      exact next _ rfl rfl rfl

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Three real retry instructions advance the pointer and dispatch the remaining count. -/
theorem flush_retry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : ∀ offset : Nat, offset ∈ [32,35,38] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi+data.regs.rax,rdx := data.regs.rdx-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+
        (if data.regs.rdx.toBitVec-data.regs.rax.toBitVec=0#64 then 72 else 40)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+32⟩ := by
  refine runsWith_reader_scalar_step executor (outside 32 (by decide))
    (flush_scalar_fetch_32 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 35 (by decide))
    (flush_scalar_fetch_35 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 38 (by decide))
    (flush_scalar_fetch_38 data.dmem base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl (by rw [UInt64.add_comm data.regs.rax data.regs.rsi])

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The real MOV restores Linux write's syscall number from the retained descriptor. -/
theorem flush_number_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : base+40 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rdi} →
      runsWith execute stop post fuel ⟨current,base+43⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+40⟩ := by
  refine runsWith_reader_scalar_step executor outside (flush_scalar_fetch_40 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- Every positive bounded write reduces the remaining count without word wrap. -/
theorem flush_remaining_progress (remaining written : UInt64)
    (positive : 0 < written.toNat) (bounded : written.toNat ≤ remaining.toNat) :
    (remaining-written).toNat=remaining.toNat-written.toNat ∧
      (remaining-written).toNat < remaining.toNat := by
  have order : written ≤ remaining := by simpa only [UInt64.le_iff_toNat_le] using bounded
  have exactCount := UInt64.toNat_sub_of_le remaining written order
  exact ⟨exactCount,by rw [exactCount]; omega⟩

/-- Pointer addition preserves the exact logical prefix offset at machine-word width. -/
theorem flush_pointer_advance (start written : UInt64) (done : Nat) :
    UInt64.ofBitVec (start.toBitVec+BitVec.ofNat 64 done)+written=
      UInt64.ofBitVec (start.toBitVec+BitVec.ofNat 64 (done+written.toNat)) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add]
  change (start.toBitVec+BitVec.ofNat 64 done)+written.toBitVec=
    start.toBitVec+BitVec.ofNat 64 (done+written.toNat)
  have bits : BitVec.ofNat 64 written.toNat=written.toBitVec := BitVec.ofNat_toNat 64 written.toBitVec
  simp only [BitVec.ofNat_add,bits,BitVec.add_assoc]

/-- Two equally sized byte sequences read at the same address are equal. -/
theorem bytesAt_unique (mem : DataMem) (address : BitVec 64) (first second : List UInt8)
    (firstRead : BytesAt mem address first) (secondRead : BytesAt mem address second)
    (length : first.length=second.length) : first=second := by
  apply List.ext_getElem?
  intro index
  by_cases small : index < first.length
  · have other : index < second.length := by omega
    have same := (firstRead index small).symm.trans (secondRead index other)
    simpa only [getElem!_pos first index small,getElem!_pos second index other,
      List.getElem?_eq_getElem small,List.getElem?_eq_getElem other] using same
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- Every copied kernel chunk is the exact next prefix of the stable buffer. -/
theorem flush_chunk_prefix (mem : DataMem) (address : BitVec 64)
    (payload chunk : ByteArray) (done : Nat)
    (fits : done+chunk.size ≤ payload.size)
    (payloadRead : BytesAt mem address payload.toList)
    (chunkRead : BytesAt mem (address+BitVec.ofNat 64 done) chunk.toList) :
    chunk.toList=(payload.toList.drop done).take chunk.size := by
  let expected := (payload.toList.drop done).take chunk.size
  have expectedLength : expected.length=chunk.size := by
    simp only [expected,List.length_take,List.length_drop,Mochi.Impl.BA.length_toList]
    exact Nat.min_eq_left (by omega)
  have expectedRead := bytesAt_fragment address payload.toList expected done payloadRead
    (by rw [expectedLength]) (by simpa only [expectedLength,Mochi.Impl.BA.length_toList] using fits)
  exact (bytesAt_unique mem (address+BitVec.ofNat 64 done) expected chunk.toList expectedRead chunkRead
    (by simp only [expectedLength,Mochi.Impl.BA.length_toList])).symm

/-- Appending the next physical chunk preserves the logical output-prefix equation. -/
theorem flush_trace_append (initial payload written chunk : ByteArray) (done : Nat)
    (before : written.toList=initial.toList ++ payload.toList.take done)
    (piece : chunk.toList=(payload.toList.drop done).take chunk.size) :
    (written ++ chunk).toList=initial.toList ++ payload.toList.take (done+chunk.size) := by
  rw [Mochi.Impl.BA.toList_append,before,piece,List.take_add,List.append_assoc]

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- A positive partial write executes all six ordinary retry instructions before the next syscall. -/
theorem flush_partial_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : ∀ offset : Nat, offset ∈ [45,48,32,35,38,40] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (shortWrite : data.regs.rax.toNat < data.regs.rdx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        {data.regs with
          rax := data.regs.rdi
          rsi := data.regs.rsi+data.regs.rax
          rdx := data.regs.rdx-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+43⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+45⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat) := by omega
  have remains : data.regs.rdx.toBitVec-data.regs.rax.toBitVec ≠ 0#64 := by
    intro equal
    have words := congrArg (fun value : BitVec 64 => value+data.regs.rax.toBitVec) equal
    simp only [BitVec.sub_add_cancel,BitVec.zero_add] at words
    have numbers := congrArg BitVec.toNat words
    change data.regs.rdx.toNat=data.regs.rax.toNat at numbers
    omega
  apply flush_response_exec execute executor data base stop (fuel+4) post code
    ⟨outside 45 (by decide),outside 48 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec flushBytes := by simpa only [testMemory] using code
  apply flush_retry_exec execute executor tested base stop (fuel+1) post testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,remains,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec flushBytes := by
    simpa only [advanceMemory,testMemory] using code
  apply flush_number_exec execute executor advanced base stop fuel post advancedCode (outside 40 (by decide))
  intro numbered numberMemory numberVectors numberRegisters
  apply resume
  · exact numberMemory.trans (advanceMemory.trans testMemory)
  · exact numberVectors.trans (advanceVectors.trans testVectors)
  · rw [numberRegisters,advanceRegisters,testRegisters]

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- A final positive write executes the real retry, counter clear and caller return. -/
theorem flush_final_response_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (old : Int)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (codeOwned : ∀ index, index < flushBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121888).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [45,48,32,35,38,72,83] → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rax.toNat) (signed : data.regs.rax.toNat < 2^63)
    (allWritten : data.regs.rax=data.regs.rdx)
    (writable : Mem.loadInt data.dmem (base+2121888).toBitVec 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result
      {data with dmem := Mem.storeInt data.dmem (base+2121888).toBitVec 8 0} data.regs.rax)
      7 ⟨data,base+45⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63 ≤ data.regs.rax.toNat) := by omega
  have zero : data.regs.rdx.toBitVec-data.regs.rax.toBitVec=0#64 := by simp only [allWritten,BitVec.sub_self]
  apply flush_response_exec execute executor data base stop 5 _ code
    ⟨outside 45 (by decide),outside 48 (by decide)⟩
  intro tested testMemory testVectors testRegisters
  simp only [good,↓reduceIte]
  have testedCode : BytesAt tested.dmem base.toBitVec flushBytes := by simpa only [testMemory] using code
  apply flush_retry_exec execute executor tested base stop 2 _ testedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp)
  intro advanced advanceMemory advanceVectors advanceRegisters
  simp only [testRegisters,zero,↓reduceIte]
  have advancedCode : BytesAt advanced.dmem base.toBitVec flushBytes := by
    simpa only [advanceMemory,testMemory] using code
  have advancedStack : ∀ index, index < 8 → owned (advanced.regs.rsp.toBitVec+BitVec.ofNat 64 index) := by
    simpa only [advanceRegisters,testRegisters] using stackOwned
  have advancedReturn : Mem.loadInt advanced.dmem advanced.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [advanceMemory,testMemory,advanceRegisters,testRegisters] using returnWord
  have finished := flush_finish_exec execute executor owned advanced base stop old advancedCode codeOwned
    advancedStack disjoint ⟨outside 72 (by decide),outside 83 (by decide)⟩
    (by simpa only [advanceMemory,testMemory] using writable) advancedReturn
  apply runsWith_post_mono (fun final result => ?_) finished
  simpa only [U8Result,advanceMemory,testMemory,advanceVectors,testVectors,advanceRegisters,testRegisters] using result

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Seven real entry instructions establish the exact first write arguments for a nonempty buffer. -/
theorem flush_nonempty_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (length : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,7,10,12,19,24,40] → base+.ofNat offset ≠ stop)
    (positive : 0 < length.toNat)
    (count : Mem.loadInt data.dmem (base+2121888).toBitVec 8=some (length.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        {data.regs with
          rax := 1
          rdi := 1
          rsi := UInt64.ofBitVec (base+2121920).toBitVec
          rdx := length} →
      runsWith execute stop post fuel ⟨current,base+43⟩) :
    runsWith execute stop post (fuel+7) ⟨data,base⟩ := by
  have nonzero : length.toBitVec ≠ 0#64 := by
    intro equal
    have number := congrArg BitVec.toNat equal
    change length.toNat=0 at number
    omega
  apply flush_entry_exec execute executor data base stop length (fuel+4) post code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp) count
  intro entry entryMemory entryVectors entryRegisters
  simp only [nonzero,↓reduceIte]
  have entryCode : BytesAt entry.dmem base.toBitVec flushBytes := by simpa only [entryMemory] using code
  apply flush_write_prepare_exec execute executor entry base stop fuel post entryCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl | rfl <;> simp)
  intro prepared prepareMemory prepareVectors prepareRegisters
  apply resume
  · exact prepareMemory.trans entryMemory
  · exact prepareVectors.trans entryVectors
  · rw [prepareRegisters,entryRegisters]

end Mochi.Machine.Mread.Syscall
