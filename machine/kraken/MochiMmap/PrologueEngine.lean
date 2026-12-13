import MochiMmap.ShimCpu
import MochiMmap.ElfPrologue

namespace Mochi.Machine.Mmap

/-- All seven caller-save instructions retain scalar effects in the mixed engine. -/
theorem open_save_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (a b c z : UInt8) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (openSaveBytes large a b c z))
    (hOffset : offset ∈ [0,4,6,13,15,16,17]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩ =
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
  rcases hOffset with rfl | hRest
  · have hPrefix := bytesAt_fragment base.toBitVec (openSaveBytes large a b c z)
      [0xf3,0x0f,0x1e,0xfa] 0 hBytes (by cases large <;> rfl)
      (by cases large <;> simp [openSaveBytes])
    apply constructor_endbr64 lookup
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl, Int64.add_zero, BitVec.add_zero] using hPrefix
  · rcases hRest with rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply constructor_scalar_at lookup d base (openSaveBytes large a b c z) _ hBytes <;>
      cases large <;> simp [openSaveBytes]

/-- TLS preparation retains its FS-relative load and remaining scalar effects. -/
theorem open_prepare_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (a b c z : UInt8) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (openPrepareBytes large a b c z))
    (hOffset : offset ∈ [0,9,17,20]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩ =
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
  rcases hOffset with rfl | rfl | rfl | rfl <;>
    apply constructor_scalar_at lookup d base (openPrepareBytes large a b c z) _ hBytes <;>
    cases large <;> simp [openPrepareBytes]


end Mochi.Machine.Mmap
