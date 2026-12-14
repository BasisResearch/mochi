import MochiMread.SpanPrepare

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The emitted output store writes its entire native word. -/
theorem span_store_114_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+114≠stop)
    (writable : Mem.loadInt data.dmem data.regs.r9.toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem data.regs.r9.toBitVec 8 data.regs.rax.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+117⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+114⟩ := by
  refine runsWith_reader_scalar_step executor outside (span_fetch_114 _ base code) ?_
  simp_mmap_at
  simp only [MachineData.store,writable,Effects.All]
  apply resume <;> rfl

/-- The emitted output store writes its entire native word. -/
theorem span_store_164_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+164≠stop)
    (writable : Mem.loadInt data.dmem data.regs.r8.toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem data.regs.r8.toBitVec 8 data.regs.rdx.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+167⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+164⟩ := by
  refine runsWith_reader_scalar_step executor outside (span_fetch_164 _ base code) ?_
  simp_mmap_at
  simp only [MachineData.store,writable,Effects.All]
  apply resume <;> rfl

/-- The emitted output store writes its entire native word. -/
theorem span_store_180_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+180≠stop)
    (writable : Mem.loadInt data.dmem data.regs.r8.toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem data.regs.r8.toBitVec 8 data.regs.rdx.toBitVec.toInt →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+183⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+180⟩ := by
  refine runsWith_reader_scalar_step executor outside (span_fetch_180 _ base code) ?_
  simp_mmap_at
  simp only [MachineData.store,writable,Effects.All]
  apply resume <;> rfl

/-- The actual RET reloads the native return word and retains the caller frame. -/
theorem span_return_167_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+167≠stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data data.regs.rax) 1 ⟨data,base+167⟩ := by
  refine runsWith_reader_scalar_step executor outside (span_fetch_167 _ base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

/-- The actual RET reloads the native return word and retains the caller frame. -/
theorem span_return_183_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+183≠stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (U8Result data data.regs.rax) 1 ⟨data,base+183⟩ := by
  refine runsWith_reader_scalar_step executor outside (span_fetch_183 _ base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith,U8Result]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_store_114_exec
#print axioms Mochi.Machine.Mread.span_store_164_exec
#print axioms Mochi.Machine.Mread.span_store_180_exec
#print axioms Mochi.Machine.Mread.span_return_167_exec
#print axioms Mochi.Machine.Mread.span_return_183_exec
