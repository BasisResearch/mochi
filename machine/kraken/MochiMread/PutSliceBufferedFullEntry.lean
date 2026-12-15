import MochiMread.PutSliceBufferedSource

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual positive-length and full-buffer guards reach the inline flush before copying any new byte. -/
theorem put_slice_full_buffer_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[235,242,248,251,257,264,271,278] → base+Int64.ofNat offset≠stop)
    (count : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some 65536)
    (small : data.regs.r9.toNat≤32767) (positive : data.regs.r9≠0)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := 65536,r10 := UInt64.ofBitVec (base+2119808).toBitVec} →
      runsWith execute stop post fuel ⟨current,base+392⟩) :
    runsWith execute stop post (fuel+8) ⟨data,base+235⟩ := by
  apply put_slice_small_length_exec execute executor data base stop (fuel+4) post code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega) small positive
  intro sized sizeMemory sizeVectors sizeRegisters
  apply put_slice_buffer_dispatch_exec execute executor sized base stop 65536 fuel post
    (by simpa only [sizeMemory] using code) (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by simpa only [sizeMemory,show (65536 : UInt64).toNat=65536 by rfl,
      show ((65536 : Nat) : Int)=65536 by rfl] using count)
  intro current memory vectors registers
  simp only [show (65536 : UInt64).toNat=65536 by rfl,ite_true]
  apply resume current (memory.trans sizeMemory) (vectors.trans sizeVectors)
  simpa only [sizeRegisters] using registers

end Mochi.Machine.Mread
