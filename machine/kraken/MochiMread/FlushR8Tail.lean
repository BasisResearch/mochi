import MochiMread.ErrorWriteComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

theorem flush_return_r8_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : base+83 ≠ stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (fun final => U8Result data data.regs.rax final ∧
      final.data.regs.r8=data.regs.r8) 1 ⟨data,base+83⟩ := by
  refine runsWith_reader_scalar_step executor outside (flush_scalar_fetch_83 data.dmem base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

/-- Clearing the real count word and returning retain protected code and the caller frame. -/

theorem flush_finish_r8_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (old : Int)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (codeOwned : ∀ index, index < flushBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121888).toBitVec+BitVec.ofNat 64 index)
    (outside : base+72 ≠ stop ∧ base+83 ≠ stop)
    (writable : Mem.loadInt data.dmem (base+2121888).toBitVec 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (fun final => U8Result
      {data with dmem := Mem.storeInt data.dmem (base+2121888).toBitVec 8 0} data.regs.rax final ∧
      final.data.regs.r8=data.regs.r8) 2 ⟨data,base+72⟩ := by
  apply flush_clear_exec execute executor data base stop old 1 _ code outside.1 writable
  intro cleared memory vectors registers
  have frame : ∀ address, owned address → cleared.dmem.get? address=data.dmem.get? address := by
    intro address member
    rw [memory]
    exact Mem.get?_storeInt_of_ne data.dmem (base+2121888).toBitVec address 8 0 (disjoint address member)
  have currentCode := bytesAt_frame frame codeOwned code
  have currentReturn : Mem.loadInt cleared.dmem cleared.regs.rsp.toBitVec 8=some stop.toInt := by
    rw [registers,loadInt_frame _ 8 frame stackOwned]
    exact returnWord
  have returned := flush_return_r8_exec execute executor cleared base stop currentCode outside.2 currentReturn
  apply runsWith_post_mono (fun final result => ?_) returned
  simpa only [U8Result,memory,vectors,registers] using result

/-- An empty buffer flush executes five actual instructions and retains the caller frame. -/

theorem flush_empty_r8_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (codeOwned : ∀ index, index < flushBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121888).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [0,7,10,72,83] → base+.ofNat offset ≠ stop)
    (empty : Mem.loadInt data.dmem (base+2121888).toBitVec 8=some 0)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (fun final => U8Result
      {data with dmem := Mem.storeInt data.dmem (base+2121888).toBitVec 8 0} data.regs.rax final ∧
      final.data.regs.r8=data.regs.r8)
      5 ⟨data,base⟩ := by
  apply flush_entry_exec execute executor data base stop 0 2 _ code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp) (by simpa only [show ((0 : UInt64).toNat : Int)=0 by rfl] using empty)
  intro entry memory vectors registers
  simp only [show (0 : UInt64).toBitVec=0#64 by rfl,↓reduceIte]
  have currentCode : BytesAt entry.dmem base.toBitVec flushBytes := by simpa only [memory] using code
  have currentStack : ∀ index, index < 8 → owned (entry.regs.rsp.toBitVec+BitVec.ofNat 64 index) := by
    simpa only [registers] using stackOwned
  have currentReturn : Mem.loadInt entry.dmem entry.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [memory,registers] using returnWord
  have returned := flush_finish_r8_exec execute executor owned entry base stop 0 currentCode codeOwned currentStack
    disjoint ⟨outside 72 (by decide),outside 83 (by decide)⟩ (by simpa only [memory] using empty) currentReturn
  apply runsWith_post_mono (fun final result => ?_) returned
  simpa only [U8Result,memory,vectors,registers] using result

theorem flush_final_response_r8_exec (execute : MachineState → Effects)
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
    runsWith execute stop (fun final => U8Result
      {data with dmem := Mem.storeInt data.dmem (base+2121888).toBitVec 8 0} data.regs.rax final ∧
      final.data.regs.r8=data.regs.r8)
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
  have finished := flush_finish_r8_exec execute executor owned advanced base stop old advancedCode codeOwned
    advancedStack disjoint ⟨outside 72 (by decide),outside 83 (by decide)⟩
    (by simpa only [advanceMemory,testMemory] using writable) advancedReturn
  apply runsWith_post_mono (fun final result => ?_) finished
  simpa only [U8Result,advanceMemory,testMemory,advanceVectors,testVectors,advanceRegisters,testRegisters] using result

end Mochi.Machine.Mread
