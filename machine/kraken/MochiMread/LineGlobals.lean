import MochiMread.LineStore

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The emitted RIP-relative load reads the change-table descriptor word. -/
theorem reader_line_global_23_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+23 ≠ stop)
    (word : Mem.loadInt data.dmem (base+2115592).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := value} →
      runsWith execute stop post fuel ⟨current,base+30⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+23⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_23 base code) ?_
  simp_mmap_at
  have address : base.toBitVec+23#64+7#64+2115562#64=(base+2115592).toBitVec := by
    simp only [Int64.toBitVec_add,show (2115592 : Int64).toBitVec=2115592#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

/-- The emitted RIP-relative load reads the change-table descriptor word. -/
theorem reader_line_global_45_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+45 ≠ stop)
    (word : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := value} →
      runsWith execute stop post fuel ⟨current,base+52⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+45⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_45 base code) ?_
  simp_mmap_at
  have address : base.toBitVec+45#64+7#64+2115532#64=(base+2115584).toBitVec := by
    simp only [Int64.toBitVec_add,show (2115584 : Int64).toBitVec=2115584#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

/-- The emitted RIP-relative load reads the change-table descriptor word. -/
theorem reader_line_global_128_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+128 ≠ stop)
    (word : Mem.loadInt data.dmem (base+2115592).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := value} →
      runsWith execute stop post fuel ⟨current,base+135⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+128⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_128 base code) ?_
  simp_mmap_at
  have address : base.toBitVec+128#64+7#64+2115457#64=(base+2115592).toBitVec := by
    simp only [Int64.toBitVec_add,show (2115592 : Int64).toBitVec=2115592#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

/-- The emitted RIP-relative load reads the change-table descriptor word. -/
theorem reader_line_global_161_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+161 ≠ stop)
    (word : Mem.loadInt data.dmem (base+2115584).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := value} →
      runsWith execute stop post fuel ⟨current,base+168⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+161⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_161 base code) ?_
  simp_mmap_at
  have address : base.toBitVec+161#64+7#64+2115416#64=(base+2115584).toBitVec := by
    simp only [Int64.toBitVec_add,show (2115584 : Int64).toBitVec=2115584#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

/-- The entire common end-store, interval guard and return block preserves the caller frame. -/
theorem reader_line_finish_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (start : UInt64) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (codeOwned : ∀ offset, offset < readerLineBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (startOwned : ∀ offset, offset < 8 → owned (data.regs.r8.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rdx.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [110,113,116,118] → base+.ofNat offset ≠ stop)
    (writable : Mem.loadInt data.dmem data.regs.rdx.toBitVec 8=some old)
    (startWord : Mem.loadInt data.dmem data.regs.r8.toBitVec 8=some (start.toNat : Int))
    (ordered : start.toNat ≤ data.regs.rax.toNat)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop
      (U8Result {data with dmem := Mem.storeInt data.dmem data.regs.rdx.toBitVec 8 data.regs.rax.toBitVec.toInt}
        data.regs.rax) 4 ⟨data,base+110⟩ := by
  let written := Mem.storeInt data.dmem data.regs.rdx.toBitVec 8 data.regs.rax.toBitVec.toInt
  let after := {data with dmem := written}
  have frame : ∀ address, owned address → written.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    exact disjoint address member
  have codeAfter := bytesAt_frame frame codeOwned code
  have startAfter : Mem.loadInt written data.regs.r8.toBitVec 8=some (start.toNat : Int) := by
    rw [loadInt_frame _ 8 frame startOwned]
    exact startWord
  have returnAfter : Mem.loadInt written data.regs.rsp.toBitVec 8=some stop.toInt := by
    rw [loadInt_frame _ 8 frame stackOwned]
    exact returnWord
  refine reader_line_store_end_exec execute executor data base stop old 3 (U8Result after data.regs.rax)
    code (outside 110 (by decide)) writable ?_
  intro stored memory vectors registers
  have storeFrame : WordFrame after stored := by
    constructor
    · exact memory
    · exact vectors
    all_goals rw [registers]
  have run := reader_line_compare_return_exec execute executor stored base stop start
    (by simpa only [memory] using codeAfter) (by
      intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by simpa only [memory,registers] using startAfter)
    (by simpa only [registers] using ordered)
    (by simpa only [memory,registers] using returnAfter)
  apply runsWith_post_mono (fun final returned => storeFrame.result returned)
  simpa only [registers] using run

/-- The four real entry instructions retain both output pointers and dispatch the zero index. -/
theorem reader_line_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,3,6,9] → base+.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rcx := data.regs.rdi,r8 := data.regs.rsi} →
      runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rdi.toBitVec=0#64 then 11 else 64)⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide)) (reader_line_fetch_0 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 3 (by decide)) (reader_line_fetch_3 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 6 (by decide)) (reader_line_fetch_6 base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 9 (by decide)) (reader_line_fetch_9 base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl rfl

/-- The first size guard follows the actual short-read branch. -/
theorem reader_line_end_short_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+30 ≠ stop ∧ base+34 ≠ stop)
    (short : data.regs.rax.toNat ≤ 7)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel ⟨current,base+108⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+30⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (reader_line_fetch_30 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (reader_line_fetch_34 base code) ?_
  simp_mmap_at
  have equal : data.regs.rax.toBitVec-7#64=0#64 ↔ data.regs.rax.toNat=7 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : data.regs.rax.toNat < 7 ∨ data.regs.rax.toBitVec-7#64=0#64 := by
    rw [equal]
    omega
  simp only [guard,↓reduceIte,Effects.All]
  apply resume <;> rfl

/-- The long end-word path checks the remaining byte capacity before its load. -/
theorem reader_line_end_capacity_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : ∀ offset : Nat, offset ∈ [30,34,36,40,43] → base+.ofNat offset ≠ stop)
    (long : 8 ≤ data.regs.rax.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := data.regs.rax-8} →
      runsWith execute stop post fuel ⟨current,base+
        (if data.regs.rax.toNat-8 < data.regs.rsi.toNat then 108 else 45)⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+30⟩ := by
  refine runsWith_reader_scalar_step executor (outside 30 (by decide)) (reader_line_fetch_30 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 34 (by decide)) (reader_line_fetch_34 base code) ?_
  simp_mmap_at
  have equal : data.regs.rax.toBitVec-7#64=0#64 ↔ data.regs.rax.toNat=7 := by
    rw [bv_sub_zero_nat]
    rfl
  have notShort : ¬(data.regs.rax.toNat < 7 ∨ data.regs.rax.toBitVec-7#64=0#64) := by
    rw [equal]
    omega
  simp only [notShort,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 36 (by decide)) (reader_line_fetch_36 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 40 (by decide)) (reader_line_fetch_40 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 43 (by decide)) (reader_line_fetch_43 base code) ?_
  simp_mmap_at
  have remaining : (data.regs.rax-8).toNat=data.regs.rax.toNat-8 := by
    rw [UInt64.toNat_sub]
    simp only [show (8 : UInt64).toNat=8 by rfl]
    have bound := data.regs.rax.toNat_lt
    omega
  have modular : (18446744073709551608+data.regs.rax.toNat)%18446744073709551616=
      data.regs.rax.toNat-8 := by
    have bound := data.regs.rax.toNat_lt
    omega
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [modular] at guard
    simp only [guard,↓reduceIte] at next
    exact next _ rfl rfl rfl

end Mochi.Machine.Mread
