import MochiMread.PutSliceZeroFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- An admitted empty slice executes both native guards and preserves its exact size and offset. -/
theorem put_slice_zero_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [6,9,15,18,21,24] → base+Int64.ofNat offset≠stop)
    (empty : data.regs.rcx=0) (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r9 := 0} →
      runsWith execute stop post fuel ⟨current,base+30⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+6⟩ := by
  apply put_slice_size_guard_exec execute executor data base stop (fuel+4) post code
    ⟨outside 6 (by decide),outside 9 (by decide)⟩
  intro sized sizeMemory sizeVectors sizeRegisters
  have sizeGuard : ¬data.regs.rsi.toNat<data.regs.rcx.toNat := by
    rw [empty]
    change ¬data.regs.rsi.toNat<0
    omega
  simp only [sizeGuard,↓reduceIte]
  apply put_slice_remainder_exec execute executor sized base stop (fuel+2) post
    (by simpa only [sizeMemory] using code) ⟨outside 15 (by decide),outside 18 (by decide)⟩
  intro left leftMemory leftVectors leftRegisters
  have subtractZero (word : UInt64) : word-0=word := by
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_sub,show (0 : UInt64).toBitVec=0#64 by rfl,BitVec.sub_zero]
  have leftRegs : left.regs={data.regs with r9 := 0} := by
    rw [leftRegisters,sizeRegisters,empty,subtractZero]
  apply put_slice_offset_guard_exec execute executor left base stop fuel post
    (by simpa only [leftMemory,sizeMemory] using code) ⟨outside 21 (by decide),outside 24 (by decide)⟩
  intro checked memory vectors registers
  have offsetGuard : ¬left.regs.rsi.toNat<left.regs.rdx.toNat := by
    rw [leftRegs]
    change ¬data.regs.rsi.toNat<data.regs.rdx.toNat
    exact Nat.not_lt_of_ge offsetBound
  simp only [offsetGuard,↓reduceIte]
  apply resume checked (memory.trans (leftMemory.trans sizeMemory))
    (vectors.trans (leftVectors.trans sizeVectors))
  rw [registers,leftRegs]

end Mochi.Machine.Mread
