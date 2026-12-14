import MochiMread.LineCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The emitted interval guard compares the stored start with the computed end. -/
theorem reader_line_compare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (start : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+113 ≠ stop ∧ base+116 ≠ stop)
    (startWord : Mem.loadInt data.dmem data.regs.r8.toBitVec 8=some (start.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rax.toNat < start.toNat then 189 else 118)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+113⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (reader_line_fetch_113 base code) ?_
  simp_mmap_at
  simp only [startWord,Effects.All]
  have native : BitVec.ofInt 64 (start.toNat : Int)=start.toBitVec := by simp
  have wordBound := start.toNat_lt
  have remainder : (start.toNat : Int)%18446744073709551616=start.toNat := by omega
  rw [native]
  simp only [remainder]
  refine runsWith_reader_scalar_step executor outside.2 (reader_line_fetch_116 base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl rfl

/-- A well-ordered interval returns through the real common RET. -/
theorem reader_line_compare_return_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (start : UInt64)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : ∀ offset : Nat, offset ∈ [113,116,118] → base+.ofNat offset ≠ stop)
    (startWord : Mem.loadInt data.dmem data.regs.r8.toBitVec 8=some (start.toNat : Int))
    (ordered : start.toNat ≤ data.regs.rax.toNat)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data data.regs.rax) 3 ⟨data,base+113⟩ := by
  refine reader_line_compare_exec execute executor data base stop start 1 (U8Result data data.regs.rax)
    code ⟨outside 113 (by decide),outside 116 (by decide)⟩ startWord ?_
  intro compared memory vectors registers
  have good : ¬data.regs.rax.toNat < start.toNat := by omega
  simp only [good,↓reduceIte]
  refine runsWith_reader_scalar_step executor (outside 118 (by decide))
    (reader_line_fetch_118 base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  have returned : Mem.loadInt compared.dmem compared.regs.rsp.toBitVec 8=some stop.toInt := by
    simpa only [memory,registers] using returnWord
  simp [returned,returnWord,Effects.All,runsWith,U8Result,memory,vectors,registers]

/-- The compiled end-output store writes the complete end word. -/
theorem reader_line_store_end_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+110 ≠ stop)
    (writable : Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem data.regs.rdx.toBitVec 8 data.regs.rax.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+113⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+110⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_110 base code) ?_
  simp_mmap_at
  simp only [MachineData.store,writable,Effects.All]
  apply resume <;> rfl

/-- The compiled start-output store writes the complete start word. -/
theorem reader_line_store_start_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+86 ≠ stop)
    (writable : Mem.loadInt data.dmem data.regs.r8.toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem data.regs.r8.toBitVec 8 data.regs.rax.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+89⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+86⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_86 base code) ?_
  simp_mmap_at
  simp only [MachineData.store,writable,Effects.All]
  apply resume <;> rfl

/-- The zero-index path initializes the start output to zero in RAM. -/
theorem reader_line_store_zero_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+11 ≠ stop)
    (writable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem data.regs.rsi.toBitVec 8 0 →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+18⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+11⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_11 base code) ?_
  simp_mmap_at
  simp only [MachineData.store,writable,Effects.All]
  apply resume <;> rfl

/-- The emitted CALL at offset 52 pushes its real return PC and reaches its linked target. -/
theorem reader_line_call_52_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+52 ≠ stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel
      ⟨nearCallData data (base+57),base-1696⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+52⟩ := by
  have callCode : BytesAt data.dmem (base+52).toBitVec [0xe8,0x27,0xf9,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerLineBytes [0xe8,0x27,0xf9,0xff,0xff] 52 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (52 : Int64).toBitVec=52#64 by rfl] using fragment
  have fetched := reader_line_fetch_52 base code
  have standard := rel32_call_fetchF (base+52) 0x27 0xf9 0xff 0xff callCode
  refine near_call_continue execute data (base+52) (base-1696) stop 0x27 0xf9 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+52) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-1696=base+(-1696)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (52+5 : Int64)=57 by rfl] using resume

/-- The emitted CALL at offset 168 pushes its real return PC and reaches its linked target. -/
theorem reader_line_call_168_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+168 ≠ stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel
      ⟨nearCallData data (base+173),base-1696⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+168⟩ := by
  have callCode : BytesAt data.dmem (base+168).toBitVec [0xe8,0xb3,0xf8,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerLineBytes [0xe8,0xb3,0xf8,0xff,0xff] 168 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (168 : Int64).toBitVec=168#64 by rfl] using fragment
  have fetched := reader_line_fetch_168 base code
  have standard := rel32_call_fetchF (base+168) 0xb3 0xf8 0xff 0xff callCode
  refine near_call_continue execute data (base+168) (base-1696) stop 0xb3 0xf8 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+168) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-1696=base+(-1696)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (168+5 : Int64)=173 by rfl] using resume

/-- The emitted CALL at offset 189 pushes its real return PC and reaches its linked target. -/
theorem reader_line_call_189_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+189 ≠ stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel
      ⟨nearCallData data (base+194),base-896⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+189⟩ := by
  have callCode : BytesAt data.dmem (base+189).toBitVec [0xe8,0xbe,0xfb,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerLineBytes [0xe8,0xbe,0xfb,0xff,0xff] 189 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (189 : Int64).toBitVec=189#64 by rfl] using fragment
  have fetched := reader_line_fetch_189 base code
  have standard := rel32_call_fetchF (base+189) 0xbe 0xfb 0xff 0xff callCode
  refine near_call_continue execute data (base+189) (base-896) stop 0xbe 0xfb 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+189) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-896=base+(-896)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (189+5 : Int64)=194 by rfl] using resume

end Mochi.Machine.Mread
