import MochiMread.PutSliceZeroPop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The emitted RIP-relative load reads the native touched-byte counter. -/
theorem put_slice_counter_load_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+128≠stop)
    (word : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := value} →
      runsWith execute stop post fuel ⟨current,base+135⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+128⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_zero_scalar_fetch_128 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+128#64+7#64+2119417#64=(base+2119552).toBitVec := by
    simp only [Int64.toBitVec_add,show (2119552 : Int64).toBitVec=2119552#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

/-- The actual RIP-relative store updates the complete touched-byte counter word. -/
theorem put_slice_counter_store_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+138≠stop)
    (writable : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119552).toBitVec 8 data.regs.rax.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+145⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+138⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_zero_scalar_fetch_138 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+138#64+7#64+2119407#64=(base+2119552).toBitVec := by
    simp only [Int64.toBitVec_add,show (2119552 : Int64).toBitVec=2119552#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

/-- The counter's fixed native address is disjoint from every byte of this function's code. -/
theorem put_slice_counter_code_disjoint (base : Int64) (i j : Nat) (codeBound : i<837) (wordBound : j<8) :
    base.toBitVec+BitVec.ofNat 64 i≠(base+2119552).toBitVec+BitVec.ofNat 64 j := by
  intro same
  have equal : base.toBitVec+BitVec.ofNat 64 i=base.toBitVec+BitVec.ofNat 64 (2119552+j) := by
    simpa only [Int64.toBitVec_add,show (2119552 : Int64).toBitVec=2119552#64 by rfl,
      BitVec.ofNat_add,show BitVec.ofNat 64 2119552=2119552#64 by rfl,BitVec.add_assoc] using same
  have offsets := (BitVec.add_right_inj base.toBitVec).mp equal
  have numbers := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat] at numbers
  omega

end Mochi.Machine.Mread
