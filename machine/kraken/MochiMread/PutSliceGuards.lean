import MochiMread.PutSliceScalarFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual unsigned size guard preserves the complete register file. -/
theorem put_slice_size_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+6≠stop ∧ base+9≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rsi.toNat<data.regs.rcx.toNat then 832 else 15)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+6⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_slice_scalar_fetch_6 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_slice_scalar_fetch_9 _ base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    apply next <;> rfl

/-- The actual unsigned offset guard preserves the complete register file. -/
theorem put_slice_offset_guard_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+21≠stop ∧ base+24≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel
        ⟨current,base+(if data.regs.rsi.toNat<data.regs.rdx.toNat then 832 else 30)⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+21⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_slice_scalar_fetch_21 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_slice_scalar_fetch_24 _ base code) ?_
  simp_mmap_at
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    apply next <;> rfl


/-- The real SUB and MOV retain all bytes, vectors and other registers. -/
theorem put_slice_remainder_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+15≠stop ∧ base+18≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi-data.regs.rcx,r9 := data.regs.rcx} →
      runsWith execute stop post fuel ⟨current,base+21⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+15⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (put_slice_scalar_fetch_15 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (put_slice_scalar_fetch_18 _ base code) ?_
  simp_mmap_at
  exact resume _ rfl rfl rfl

/-- Either rejected old slice bound follows its precise native branch into the diagnostic CALL block. -/
theorem put_slice_bad_guards_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [6,9,15,18,21,24] → base+Int64.ofNat offset≠stop)
    (invalid : data.regs.rsi.toNat<data.regs.rcx.toNat ∨
      data.regs.rsi.toNat-data.regs.rcx.toNat<data.regs.rdx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs.rsp=data.regs.rsp → runsWith execute stop post fuel ⟨current,base+832⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+6⟩ := by
  by_cases small : data.regs.rsi.toNat<data.regs.rcx.toNat
  · apply runsWith_fuel_mono (n := fuel+2) (by omega)
    apply put_slice_size_guard_exec execute executor data base stop fuel post code
      ⟨outside 6 (by decide),outside 9 (by decide)⟩
    intro checked memory vectors registers
    simp only [small,↓reduceIte]
    apply resume checked memory vectors
    rw [registers]
  · apply put_slice_size_guard_exec execute executor data base stop (fuel+4) post code
      ⟨outside 6 (by decide),outside 9 (by decide)⟩
    intro sized sizeMemory sizeVectors sizeRegisters
    simp only [small,↓reduceIte]
    apply put_slice_remainder_exec execute executor sized base stop (fuel+2) post
      (by simpa only [sizeMemory] using code) ⟨outside 15 (by decide),outside 18 (by decide)⟩
    intro left leftMemory leftVectors leftRegisters
    apply put_slice_offset_guard_exec execute executor left base stop fuel post
      (by simpa only [leftMemory,sizeMemory] using code) ⟨outside 21 (by decide),outside 24 (by decide)⟩
    intro checked memory vectors registers
    have subNat : (data.regs.rsi-data.regs.rcx).toNat=data.regs.rsi.toNat-data.regs.rcx.toNat := by
      rw [UInt64.toNat_sub]
      have sizeBound := data.regs.rsi.toNat_lt
      have lengthBound := data.regs.rcx.toNat_lt
      omega
    have guard : left.regs.rsi.toNat<left.regs.rdx.toNat := by
      rw [leftRegisters,sizeRegisters]
      simp only [subNat]
      rcases invalid with impossible | invalidOffset
      · exact False.elim (small impossible)
      · exact invalidOffset
    simp only [guard,↓reduceIte]
    apply resume checked (memory.trans (leftMemory.trans sizeMemory))
      (vectors.trans (leftVectors.trans sizeVectors))
    rw [registers,leftRegisters,sizeRegisters]

end Mochi.Machine.Mread
