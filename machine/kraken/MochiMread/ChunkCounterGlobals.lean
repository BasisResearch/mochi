import MochiMread.ChunkFetch
import MochiMread.PutSliceZeroGlobals

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The emitted RIP-relative load reads the native touched-byte counter. -/
theorem put_slice_chunk_counter_load_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+524≠stop)
    (word : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := value} →
      runsWith execute stop post fuel ⟨current,base+531⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+524⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_chunk_scalar_fetch_524 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+524#64+7#64+2119021#64=(base+2119552).toBitVec := by
    simp only [Int64.toBitVec_add,show (2119552 : Int64).toBitVec=2119552#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

/-- The actual RIP-relative store updates the complete touched-byte counter word. -/
theorem put_slice_chunk_counter_store_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+534≠stop)
    (writable : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119552).toBitVec 8 data.regs.rax.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+541⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+534⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_chunk_scalar_fetch_534 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+534#64+7#64+2119011#64=(base+2119552).toBitVec := by
    simp only [Int64.toBitVec_add,show (2119552 : Int64).toBitVec=2119552#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

end Mochi.Machine.Mread
