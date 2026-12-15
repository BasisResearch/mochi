import MochiMread.PutSliceBufferedFillBounds

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- A partial chunk that fills the buffer stores the exact count and advances its source into the actual inline flush. -/
theorem put_slice_filling_finish_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[338,341,348,351,357,360,367] → base+Int64.ofNat offset≠stop)
    (count : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (unfinished : data.regs.r9≠data.regs.rcx) (filled : data.regs.rcx+data.regs.rdx=65536)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119776).toBitVec 8 (65536#64).toInt →
      current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := 65536,
        r9 := data.regs.r9-data.regs.rcx,
        r8 := data.regs.rcx+data.regs.r8} →
      runsWith execute stop post fuel ⟨current,base+392⟩) :
    runsWith execute stop post (fuel+7) ⟨data,base+338⟩ := by
  apply put_slice_count_dispatch_exec execute executor data base stop old (fuel+3) post code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega) count
  intro counted countMemory countVectors countRegisters
  simp only [unfinished,ite_false]
  have memory : counted.dmem=Mem.storeInt data.dmem (base+2119776).toBitVec 8 (65536#64).toInt := by
    simpa only [filled,show (65536 : UInt64).toBitVec=65536#64 by rfl] using countMemory
  have codeAfter : BytesAt counted.dmem base.toBitVec readerPutSliceBytes := by
    rw [memory]
    intro index bounded
    exact (Mem.get?_storeInt_of_ne data.dmem (base+2119776).toBitVec
      (base.toBitVec+BitVec.ofNat 64 index) 8 (65536#64).toInt (fun slot inside =>
        put_slice_count_code_disjoint base index slot
          (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded) inside)).trans
      (code index bounded)
  apply put_slice_source_dispatch_exec execute executor counted base stop fuel post codeAfter (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega)
  intro current finalMemory finalVectors finalRegisters
  simp only [countRegisters,filled,show (65536 : UInt64).toNat=65536 by rfl,ite_true]
  apply resume current
  · exact finalMemory.trans memory
  · exact finalVectors.trans countVectors
  · simpa only [countRegisters,filled] using finalRegisters

end Mochi.Machine.Mread
