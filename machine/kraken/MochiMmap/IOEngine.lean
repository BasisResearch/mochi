import MochiMmap.ConstructorCpu
import MochiMmap.IOSuccess

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The emitted object args instructions retain their scalar effects. -/
theorem object_args_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (external : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (objectAllocArgsBytes external))
    (hOffset : offset ∈ [0]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl
  · apply constructor_scalar_at lookup d base (objectAllocArgsBytes external) 0 hBytes <;>
      simp [objectAllocArgsBytes]

/-- The emitted io guard instructions retain their scalar effects. -/
theorem io_guard_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (ioAllocGuardBytes large))
    (hOffset : offset ∈ [0, 3]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl
  · apply constructor_scalar_at lookup d base (ioAllocGuardBytes large) 0 hBytes <;>
      simp [ioAllocGuardBytes]
  · apply constructor_scalar_0f lookup ⟨d,base+.ofNat 3⟩ 0x84
    · simpa [ioAllocGuardBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat'] using hBytes 3 (by simp [ioAllocGuardBytes])
    · have hByte := hBytes 4 (by simp [ioAllocGuardBytes])
      simpa [ioAllocGuardBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.add_assoc,
        show (BitVec.ofNat 64 3)+1#64=BitVec.ofNat 64 4 by decide] using hByte
    · decide

/-- The emitted io words instructions retain their scalar effects. -/
theorem io_words_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (error : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (ioResultWordsBytes error))
    (hOffset : offset ∈ [0, 10, 14]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl | rfl
  · apply constructor_scalar_at lookup d base (ioResultWordsBytes error) 0 hBytes <;>
      simp [ioResultWordsBytes,ioResultHeaderBytes]
  · apply constructor_scalar_at lookup d base (ioResultWordsBytes error) 10 hBytes <;>
      simp [ioResultWordsBytes,ioResultHeaderBytes]
  · apply constructor_scalar_at lookup d base (ioResultWordsBytes error) 14 hBytes <;>
      simp [ioResultWordsBytes,ioResultHeaderBytes]

/-- The emitted io jump instructions retain their scalar effects. -/
theorem io_jump_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (ioSuccessJumpBytes large))
    (hOffset : offset ∈ [0]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl
  · apply constructor_scalar_at lookup d base (ioSuccessJumpBytes large) 0 hBytes <;>
      simp [ioSuccessJumpBytes]

/-- The emitted open load instructions retain their scalar effects. -/
theorem open_load_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (openEpilogueBytes large))
    (hOffset : offset ∈ [0]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl
  · apply constructor_scalar_at lookup d base (openEpilogueBytes large) 0 hBytes <;>
      simp [openEpilogueBytes]

/-- The emitted canary check instructions retain their scalar effects. -/
theorem canary_check_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (canaryCheckBytes))
    (hOffset : offset ∈ [0, 9]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl
  · apply constructor_scalar_at lookup d base (canaryCheckBytes) 0 hBytes <;>
      simp [canaryCheckBytes]
  · apply constructor_scalar_0f lookup ⟨d,base+.ofNat 9⟩ 0x85
    · simpa [canaryCheckBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat'] using hBytes 9 (by simp [canaryCheckBytes])
    · have hByte := hBytes 10 (by simp [canaryCheckBytes])
      simpa [canaryCheckBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.add_assoc,
        show (BitVec.ofNat 64 9)+1#64=BitVec.ofNat 64 10 by decide] using hByte
    · decide

/-- The emitted open return instructions retain their scalar effects. -/
theorem open_return_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (openReturnBytes large))
    (hOffset : offset ∈ [0, 7, 8, 9, 11, 13]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl | rfl | rfl | rfl | rfl
  · apply constructor_scalar_at lookup d base (openReturnBytes large) 0 hBytes <;>
      simp [openReturnBytes]
  · apply constructor_scalar_at lookup d base (openReturnBytes large) 7 hBytes <;>
      simp [openReturnBytes]
  · apply constructor_scalar_at lookup d base (openReturnBytes large) 8 hBytes <;>
      simp [openReturnBytes]
  · apply constructor_scalar_at lookup d base (openReturnBytes large) 9 hBytes <;>
      simp [openReturnBytes]
  · apply constructor_scalar_at lookup d base (openReturnBytes large) 11 hBytes <;>
      simp [openReturnBytes]
  · apply constructor_scalar_at lookup d base (openReturnBytes large) 13 hBytes <;>
      simp [openReturnBytes]

end Mochi.Machine.Mmap

