import MochiMread.FlushCode
import MochiMmap.Lea

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
attribute [local irreducible] runsWith

/-- The compiled flush prefix reads the buffer count and selects the actual zero/nonzero path. -/
theorem flush_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (length : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,7,10] → base+.ofNat offset ≠ stop)
    (count : Mem.loadInt data.dmem (base+2121888).toBitVec 8=some (length.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := length} →
      runsWith execute stop post fuel
        ⟨current,base+(if length.toBitVec=0#64 then 72 else 12)⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide))
    (flush_scalar_fetch_0 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+7#64+2121881#64=(base+2121888).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121888 : Int64).toBitVec=2121888#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,count]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (length.toNat : Int))=length := by simp
  rw [native]
  refine runsWith_reader_scalar_step executor (outside 7 (by decide))
    (flush_scalar_fetch_7 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 10 (by decide))
    (flush_scalar_fetch_10 data.dmem base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl rfl

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The RIP-relative LEA supplies the actual buffer pointer with its register frame. -/
theorem flush_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : base+12 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := UInt64.ofBitVec (base+2121920).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+19⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+12⟩ := by
  refine runsWith_reader_scalar_step executor outside (flush_scalar_fetch_12 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+12)+Int64.ofNat 7)+2121901=base+2121920 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (12+7 : Int64)=19 by rfl]
  exact resume _ rfl rfl rfl

/-- The real nonempty flush preparation supplies Linux write's fd, pointer and number. -/
theorem flush_write_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : ∀ offset : Nat, offset ∈ [12,19,24,40] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 1,rdi := 1,rsi := UInt64.ofBitVec (base+2121920).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+43⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+12⟩ := by
  apply flush_pointer_exec execute executor data base stop (fuel+3) post code
    (outside 12 (by decide))
  intro pointer memory vectors registers
  have currentCode : BytesAt pointer.dmem base.toBitVec flushBytes := by simpa only [memory] using code
  refine runsWith_reader_scalar_step executor (outside 19 (by decide))
    (flush_scalar_fetch_19 pointer.dmem base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 24 (by decide))
    (flush_scalar_fetch_24 pointer.dmem base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 40 (by decide))
    (flush_scalar_fetch_40 pointer.dmem base currentCode) ?_
  simp_mmap_at
  apply resume
  · exact memory
  · exact vectors
  · rw [registers]

/-- A failed write prepares the actual exit_group(3) instruction boundary. -/
theorem flush_exit_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : ∀ offset : Nat, offset ∈ [50,52,57,62] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 231,rdi := 3,rsi := 0,rdx := 0} →
      runsWith execute stop post fuel ⟨current,base+65⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+50⟩ := by
  refine runsWith_reader_scalar_step executor (outside 50 (by decide))
    (flush_scalar_fetch_50 data.dmem base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 52 (by decide))
    (flush_scalar_fetch_52 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 57 (by decide))
    (flush_scalar_fetch_57 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 62 (by decide))
    (flush_scalar_fetch_62 data.dmem base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The final emitted store clears the actual output-buffer length word. -/
theorem flush_clear_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : base+72 ≠ stop)
    (writable : Mem.loadInt data.dmem (base+2121888).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2121888).toBitVec 8 0 →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+83⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+72⟩ := by
  refine runsWith_reader_scalar_step executor outside (flush_scalar_fetch_72 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+72#64+11#64+2121805#64=(base+2121888).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121888 : Int64).toBitVec=2121888#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

/-- The real flush RET preserves every saved register and the exact RAM state. -/
theorem flush_return_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec flushBytes)
    (outside : base+83 ≠ stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data data.regs.rax) 1 ⟨data,base+83⟩ := by
  refine runsWith_reader_scalar_step executor outside (flush_scalar_fetch_83 data.dmem base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

/-- Clearing the real count word and returning retain protected code and the caller frame. -/
theorem flush_finish_exec (execute : MachineState → Effects)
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
    runsWith execute stop (U8Result
      {data with dmem := Mem.storeInt data.dmem (base+2121888).toBitVec 8 0} data.regs.rax) 2 ⟨data,base+72⟩ := by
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
  have returned := flush_return_exec execute executor cleared base stop currentCode outside.2 currentReturn
  apply runsWith_post_mono (fun final result => ?_) returned
  simpa only [U8Result,memory,vectors,registers] using result

/-- An empty buffer flush executes five actual instructions and retains the caller frame. -/
theorem flush_empty_exec (execute : MachineState → Effects)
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
    runsWith execute stop (U8Result
      {data with dmem := Mem.storeInt data.dmem (base+2121888).toBitVec 8 0} data.regs.rax)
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
  have returned := flush_finish_exec execute executor owned entry base stop 0 currentCode codeOwned currentStack
    disjoint ⟨outside 72 (by decide),outside 83 (by decide)⟩ (by simpa only [memory] using empty) currentReturn
  apply runsWith_post_mono (fun final result => ?_) returned
  simpa only [U8Result,memory,vectors,registers] using result

end Mochi.Machine.Mread.Syscall
