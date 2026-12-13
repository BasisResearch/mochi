import MochiMmap.ConstructorCpu
import MochiMmap.OpenInitialPhase

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Every emitted openInitialBytes instruction retains its scalar effects in the mixed engine. -/
theorem open_initial_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (openInitialBytes large))
    (hOffset : offset ∈ (if large then [0] else [0,4])) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩ =
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  cases large with
  | false =>
    change offset ∈ [0, 4] at hOffset
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
    rcases hOffset with rfl | rfl <;>
      apply constructor_scalar_at lookup d base (openInitialBytes false) _ hBytes <;>
      simp [openInitialBytes]

  | true =>
    change offset ∈ [0] at hOffset
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
    rcases hOffset with rfl <;>
      apply constructor_scalar_at lookup d base (openInitialBytes true) _ hBytes <;>
      simp [openInitialBytes]

/-- Every emitted openArgsBytes instruction retains its scalar effects in the mixed engine. -/
theorem open_args_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (openArgsBytes large))
    (hOffset : offset ∈ ([0,5,if large then 9 else 8])) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩ =
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  cases large with
  | false =>
    change offset ∈ [0, 5, 8] at hOffset
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
    rcases hOffset with rfl | rfl | rfl <;>
      apply constructor_scalar_at lookup d base (openArgsBytes false) _ hBytes <;>
      simp [openArgsBytes]

  | true =>
    change offset ∈ [0, 5, 9] at hOffset
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
    rcases hOffset with rfl | rfl | rfl <;>
      apply constructor_scalar_at lookup d base (openArgsBytes true) _ hBytes <;>
      simp [openArgsBytes]

/-- Every emitted openResultBytes instruction retains its scalar effects in the mixed engine. -/
theorem open_result_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (openResultBytes large))
    (hOffset : offset ∈ ([0,2,4])) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩ =
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  cases large with
  | false =>
    change offset ∈ [0, 2, 4] at hOffset
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
    rcases hOffset with rfl | rfl | rfl <;>
      apply constructor_scalar_at lookup d base (openResultBytes false) _ hBytes <;>
      simp [openResultBytes]

  | true =>
    change offset ∈ [0, 2, 4] at hOffset
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
    rcases hOffset with rfl | rfl | rfl <;>
      apply constructor_scalar_at lookup d base (openResultBytes true) _ hBytes <;>
      simp [openResultBytes]

/-- Every emitted openTagBytes instruction retains its scalar effects in the mixed engine. -/
theorem open_tag_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (openTagBytes large))
    (hOffset : offset ∈ ([0,4])) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩ =
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  cases large with
  | false =>
    change offset ∈ [0, 4] at hOffset
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
    rcases hOffset with rfl | rfl <;>
      apply constructor_scalar_at lookup d base (openTagBytes false) _ hBytes <;>
      simp [openTagBytes]

  | true =>
    change offset ∈ [0, 4] at hOffset
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
    rcases hOffset with rfl | rfl <;>
      apply constructor_scalar_at lookup d base (openTagBytes true) _ hBytes <;>
      simp [openTagBytes]

/-- The errno load, comparison and near EINTR branch retain their scalar effects. -/
theorem open_errno_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (d : MachineData) (base : Int64) (a b c z : UInt8) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (openErrnoBytes a b c z))
    (hOffset : offset ∈ [0,2,5]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩ =
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
  rcases hOffset with rfl | rfl | rfl
  · apply constructor_scalar_at lookup d base (openErrnoBytes a b c z) 0 hBytes <;> simp [openErrnoBytes]
  · apply constructor_scalar_at lookup d base (openErrnoBytes a b c z) 2 hBytes <;> simp [openErrnoBytes]
  · apply constructor_scalar_0f lookup ⟨d,base+.ofNat 5⟩ 0x85
    · simpa [openErrnoBytes, Int64.toBitVec_add, Int64.toBitVec_ofNat'] using hBytes 5 (by simp [openErrnoBytes])
    · have hByte := hBytes 6 (by simp [openErrnoBytes])
      simpa [openErrnoBytes, Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.add_assoc,
        show (BitVec.ofNat 64 5)+1#64=BitVec.ofNat 64 6 by decide] using hByte
    · decide


end Mochi.Machine.Mmap
