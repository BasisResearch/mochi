import MochiMread.PutSliceFlushSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual RIP-relative LEA selects the full output buffer. -/
theorem put_slice_flush_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+392 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := UInt64.ofBitVec (base+2119808).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+399⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+392⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_flush_scalar_fetch_392 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,BitVec.setWidth_eq,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64]
  have target : ((base+392)+Int64.ofNat 7)+2119409=base+2119808 := by
    simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc]
    rfl
  rw [target]
  simp only [show (Int64.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (392+7 : Int64)=399 by rfl]
  exact resume _ rfl rfl rfl

/-- The five actual flush-entry instructions prepare stdout's full physical buffer write. -/
theorem put_slice_flush_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[392,399,404,409,416] → base+Int64.ofNat offset≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := 1,
        rdi := 1,
        rsi := UInt64.ofBitVec (base+2119808).toBitVec,
        rdx := 65536} →
      runsWith execute stop post fuel ⟨current,base+419⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+392⟩ := by
  apply put_slice_flush_pointer_exec execute executor data base stop (fuel+4) post code
    (outside 392 (by decide))
  intro pointer memory vectors registers
  have currentCode : BytesAt pointer.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [memory] using code
  refine runsWith_reader_scalar_step executor (outside 399 (by decide))
    (put_slice_flush_scalar_fetch_399 _ base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 404 (by decide))
    (put_slice_flush_scalar_fetch_404 _ base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 409 (by decide))
    (put_slice_flush_scalar_fetch_409 _ base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 416 (by decide))
    (put_slice_flush_scalar_fetch_416 _ base currentCode) ?_
  simp_mmap_at
  apply resume
  · exact memory
  · exact vectors
  · rw [registers]

end Mochi.Machine.Mread
