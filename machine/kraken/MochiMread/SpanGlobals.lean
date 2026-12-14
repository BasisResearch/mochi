import MochiMread.SpanSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The emitted RIP-relative load reads the mapped big-table descriptor word. -/
theorem span_global_3_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+3≠stop)
    (word : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := value} →
      runsWith execute stop post fuel ⟨current,base+10⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+3⟩ := by
  refine runsWith_reader_scalar_step executor outside (span_fetch_3 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+3#64+7#64+2115806#64=(base+2115816).toBitVec := by
    simp only [Int64.toBitVec_add,show (2115816 : Int64).toBitVec=2115816#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

/-- The emitted RIP-relative load reads the mapped big-table descriptor word. -/
theorem span_global_40_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+40≠stop)
    (word : Mem.loadInt data.dmem (base+2115808).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := value} →
      runsWith execute stop post fuel ⟨current,base+47⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+40⟩ := by
  refine runsWith_reader_scalar_step executor outside (span_fetch_40 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+40#64+7#64+2115761#64=(base+2115808).toBitVec := by
    simp only [Int64.toBitVec_add,show (2115808 : Int64).toBitVec=2115808#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

/-- The emitted RIP-relative load reads the mapped big-table descriptor word. -/
theorem span_global_117_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (value : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+117≠stop)
    (word : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (value.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := value} →
      runsWith execute stop post fuel ⟨current,base+124⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+117⟩ := by
  refine runsWith_reader_scalar_step executor outside (span_fetch_117 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+117#64+7#64+2115692#64=(base+2115816).toBitVec := by
    simp only [Int64.toBitVec_add,show (2115816 : Int64).toBitVec=2115816#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address,word]
  simp only [Effects.All]
  have native : UInt64.ofBitVec (BitVec.ofInt 64 (value.toNat : Int))=value := by simp
  rw [native]
  apply resume <;> rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_global_3_exec
#print axioms Mochi.Machine.Mread.span_global_40_exec
#print axioms Mochi.Machine.Mread.span_global_117_exec
