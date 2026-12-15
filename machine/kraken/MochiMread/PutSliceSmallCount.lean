import MochiMread.PutSliceSmallCopyEntry

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real count ADD advances the physical pending-output length. -/
theorem put_slice_small_count_add_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+338≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := data.regs.rcx+data.regs.rdx} →
      runsWith execute stop post fuel ⟨current,base+341⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+338⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_small_scalar_fetch_338 _ base code) ?_
  simp_mmap_at
  apply resume <;> rfl

/-- The real RIP-relative store writes the entire updated pending-count word. -/
theorem put_slice_small_count_store_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+341≠stop)
    (writable : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119776).toBitVec 8 data.regs.rdx.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+348⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+341⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_small_scalar_fetch_341 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+341#64+7#64+2119428#64=(base+2119776).toBitVec := by
    simp only [Int64.toBitVec_add,show (2119776 : Int64).toBitVec=2119776#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  apply resume <;> rfl

/-- Every count-word store retains the complete slice code quote. -/
theorem put_slice_count_code_disjoint (base : Int64) (i j : Nat) (codeBound : i<837) (wordBound : j<8) :
    base.toBitVec+BitVec.ofNat 64 i≠(base+2119776).toBitVec+BitVec.ofNat 64 j := by
  intro same
  have equal : base.toBitVec+BitVec.ofNat 64 i=base.toBitVec+BitVec.ofNat 64 (2119776+j) := by
    simpa only [Int64.toBitVec_add,show (2119776 : Int64).toBitVec=2119776#64 by rfl,
      BitVec.ofNat_add,show BitVec.ofNat 64 2119776=2119776#64 by rfl,BitVec.add_assoc] using same
  have offsets := (BitVec.add_right_inj base.toBitVec).mp equal
  have numbers := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat] at numbers
  omega

/-- The actual remaining-length SUB and conditional branch select the epilogue after a complete chunk. -/
theorem put_slice_small_finish_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+348≠stop ∧ base+351≠stop) (allCopied : data.regs.r9=data.regs.rcx)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r9 := 0} →
      runsWith execute stop post fuel ⟨current,base+631⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+348⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_slice_small_scalar_fetch_348 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_slice_small_scalar_fetch_351 _ base code) ?_
  simp_mmap_at
  simp only [allCopied,BitVec.sub_self,↓reduceIte,Effects.All]
  apply resume
  · rfl
  · rfl
  · simp only [UInt64.sub_self]

end Mochi.Machine.Mread
