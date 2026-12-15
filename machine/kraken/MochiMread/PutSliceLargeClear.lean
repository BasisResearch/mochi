import MochiMread.PutSliceLargeFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The native immediate store clears the actual pending-count word. -/
theorem put_slice_large_clear_count_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes) (outside : base+760≠stop)
    (writable : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119776).toBitVec 8 0 →
      current.zmms=data.zmms → current.regs=data.regs →
      runsWith execute stop post fuel ⟨current,base+771⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+760⟩ := by
  refine runsWith_reader_scalar_step executor outside (put_slice_large_scalar_fetch_760 _ base code) ?_
  simp_mmap_at
  have address : base.toBitVec+760#64+11#64+2119005#64=(base+2119776).toBitVec := by
    simp only [Int64.toBitVec_add,show (2119776 : Int64).toBitVec=2119776#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [MachineData.store,writable,Effects.All]
  exact resume _ rfl rfl rfl

/-- The actual clear and stdout setup reach the direct-write loop without changing the source cursor. -/
theorem put_slice_large_clear_start_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[760,771,776] → base+.ofNat offset≠stop)
    (writable : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119776).toBitVec 8 0 →
      current.zmms=data.zmms → current.regs={data.regs with rdi := 1} →
      runsWith execute stop post fuel ⟨current,base+784⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+760⟩ := by
  apply put_slice_large_clear_count_exec execute executor data base stop old (fuel+2) post code
    (outside 760 (by decide)) writable
  intro cleared memory vectors registers
  have currentCode : BytesAt cleared.dmem base.toBitVec readerPutSliceBytes := by
    rw [memory]
    intro index bounded
    exact (Mem.get?_storeInt_of_ne data.dmem (base+2119776).toBitVec
      (base.toBitVec+BitVec.ofNat 64 index) 8 0
      (fun slot inside => put_slice_count_code_disjoint base index slot
        (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded) inside)).trans
      (code index bounded)
  refine runsWith_reader_scalar_step executor (outside 771 (by decide))
    (put_slice_large_scalar_fetch_771 _ base currentCode) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 776 (by decide))
    (put_slice_large_scalar_fetch_776 _ base currentCode) ?_
  simp_mmap_at
  apply resume
  · exact memory
  · exact vectors
  · rw [registers]

end Mochi.Machine.Mread
