import MochiMmap.ConstructorCpu
import MochiMmap.ExternalAllocInputs

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The actual external allocation save, null test and branch retain scalar effects. -/
theorem external_guard_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (externalAllocGuardBytes large))
    (hOffset : offset ∈ [0,3,6]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl | rfl
  · apply constructor_scalar_at lookup d base (externalAllocGuardBytes large) 0 hBytes <;> simp [externalAllocGuardBytes]
  · apply constructor_scalar_at lookup d base (externalAllocGuardBytes large) 3 hBytes <;> simp [externalAllocGuardBytes]
  · apply constructor_scalar_0f lookup ⟨d,base+.ofNat 6⟩ 0x84
    · simpa [externalAllocGuardBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat'] using hBytes 6 (by simp [externalAllocGuardBytes])
    · have hByte := hBytes 7 (by simp [externalAllocGuardBytes])
      simpa [externalAllocGuardBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.add_assoc,
        show (BitVec.ofNat 64 6)+1#64=BitVec.ofNat 64 7 by decide] using hByte
    · decide

/-- All actual VEX wrapping instructions use the original constructor store effects. -/
theorem external_wrap_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec externalVexWrapBytes)
    (hOffset : offset ∈ [0,10,15,18,24]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepConstructorStoreUsing lookup ⟨d,base+.ofNat offset⟩ := by
  have hAt (index : Nat) (hIndex : index < externalVexWrapBytes.length)
      (hFirst : externalVexWrapBytes[index]! ≠ 0x66) :
      stepConstructorVectorUsing lookup ⟨d,base+.ofNat index⟩=
        stepConstructorStoreUsing lookup ⟨d,base+.ofNat index⟩ := by
    symm
    apply stepConstructorStoreUsing_nonprefix lookup _ (externalVexWrapBytes[index]!)
    · simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat'] using hBytes index hIndex
    · exact hFirst
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl | rfl | rfl | rfl <;> exact hAt _ (by decide) (by decide)

end Mochi.Machine.Mmap

