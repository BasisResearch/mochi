import MochiMread.PutSliceSmallLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Both original slice bounds pass through the native SUB and preserve the actual register projection. -/
theorem put_slice_good_guards_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [6,9,15,18,21,24] → base+Int64.ofNat offset≠stop)
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi-data.regs.rcx,r9 := data.regs.rcx} →
      runsWith execute stop post fuel ⟨current,base+30⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+6⟩ := by
  apply put_slice_size_guard_exec execute executor data base stop (fuel+4) post code
    ⟨outside 6 (by decide),outside 9 (by decide)⟩
  intro sized sizeMemory sizeVectors sizeRegisters
  have admitted : ¬data.regs.rsi.toNat<data.regs.rcx.toNat := Nat.not_lt_of_ge lengthBound
  simp only [admitted,↓reduceIte]
  apply put_slice_remainder_exec execute executor sized base stop (fuel+2) post
    (by simpa only [sizeMemory] using code) ⟨outside 15 (by decide),outside 18 (by decide)⟩
  intro left leftMemory leftVectors leftRegisters
  apply put_slice_offset_guard_exec execute executor left base stop fuel post
    (by simpa only [leftMemory,sizeMemory] using code) ⟨outside 21 (by decide),outside 24 (by decide)⟩
  intro checked memory vectors registers
  have subNat : (data.regs.rsi-data.regs.rcx).toNat=data.regs.rsi.toNat-data.regs.rcx.toNat := by
    rw [UInt64.toNat_sub]
    have sizeBound := data.regs.rsi.toNat_lt
    have actualLengthBound := data.regs.rcx.toNat_lt
    omega
  have offsetAdmitted : ¬left.regs.rsi.toNat<left.regs.rdx.toNat := by
    rw [leftRegisters,sizeRegisters]
    simp only [subNat]
    exact Nat.not_lt_of_ge offsetBound
  simp only [offsetAdmitted,↓reduceIte]
  apply resume checked (memory.trans (leftMemory.trans sizeMemory))
    (vectors.trans (leftVectors.trans sizeVectors))
  rw [registers,leftRegisters,sizeRegisters]

/-- The actual source LEA and large-write guard admit every small length. -/
theorem put_slice_small_pointer_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [30,34,41] → base+Int64.ofNat offset≠stop)
    (bounded : data.regs.rcx.toNat≤262143)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with r8 := data.regs.rdi+data.regs.rdx} →
      runsWith execute stop post fuel ⟨current,base+128⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+30⟩ := by
  refine runsWith_reader_scalar_step executor (outside 30 (by decide))
    (put_slice_zero_scalar_fetch_30 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 34 (by decide))
    (put_slice_zero_scalar_fetch_34 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 41 (by decide))
    (put_slice_zero_scalar_fetch_41 _ base code) ?_
  simp_mmap_at
  have equal : data.regs.rcx.toBitVec-262143#64=0#64 ↔ data.regs.rcx.toNat=262143 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : data.regs.rcx.toNat<262143 ∨ data.regs.rcx.toBitVec-262143#64=0#64 := by
    rw [equal]
    omega
  simp only [guard,↓reduceIte,Effects.All]
  apply resume <;> rfl

end Mochi.Machine.Mread
