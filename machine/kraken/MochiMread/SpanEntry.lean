import MochiMread.SpanGlobals

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual three entry moves retain both output addresses and the packed cell. -/
theorem span_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (size : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : ∀ pc : Nat, pc ∈ [0,3,10,13] → base+Int64.ofNat pc≠stop)
    (word : Mem.loadInt data.dmem (base+2115816).toBitVec 8=some (size.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        r8 := data.regs.rdx,
        rdx := size,
        rcx := data.regs.rdi,
        r9 := data.regs.rsi} →
      runsWith execute stop post fuel ⟨current,base+16⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide))
    (by simpa using span_fetch_0 _ base code) ?_
  simp_mmap_at
  refine span_global_3_exec execute executor _ base stop size (fuel+2) post code
    (outside 3 (by decide)) word ?_
  intro sized memory vectors registers
  refine runsWith_reader_scalar_step executor (outside 10 (by decide))
    (span_fetch_10 _ base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 13 (by decide))
    (span_fetch_13 _ base (by simpa only [memory] using code)) ?_
  simp_mmap_at
  apply resume
  · exact memory
  · exact vectors
  · rw [registers]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_entry_exec
