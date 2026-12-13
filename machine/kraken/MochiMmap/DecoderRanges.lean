import MochiMmap.ShimCpu
import MochiMmap.ElfGlobals

namespace Mochi.Machine.Mmap

/-- The checked initializer window selects its existing partial scalar decoder. -/
def initializerScalar (base pc : Int64) : Bool :=
  (List.range 39).any (fun offset => pc == base + .ofNat offset)

/-- Every initializer byte selects the scalar decoder under every relocation. -/
theorem initializerScalar_inside (base : Int64) (offset : Nat) (hOffset : offset < 39) :
    initializerScalar base (base + .ofNat offset) = true := by
  simp only [initializerScalar, List.any_eq_true]
  exact ⟨offset, List.mem_range.mpr hOffset, by simp⟩

/-- A disjoint program counter keeps the mixed constructor decoder. -/
theorem initializerScalar_outside (base pc : Int64)
    (hSeparate : ∀ offset, offset < 39 → pc ≠ base + .ofNat offset) :
    initializerScalar base pc = false := by
  simp only [initializerScalar, List.any_eq_false]
  intro offset hOffset
  simpa only [beq_iff_eq] using hSeparate offset (List.mem_range.mp hOffset)

/-- Ordered ELF ranges keep constructor bytes out of the scalar initializer window. -/
theorem initializerScalar_constructor (bias initAddress openAddress openSize offset : Nat)
    (hOrder : initAddress + 39 ≤ openAddress)
    (hBound : openAddress + openSize ≤ 2^64) (hOffset : offset < openSize) :
    initializerScalar (Int64.ofNat (bias + initAddress))
      (Int64.ofNat (bias + openAddress + offset)) = false := by
  apply initializerScalar_outside
  intro initOffset hInitOffset hEqual
  apply Elf.relocated_ranges_ne bias initAddress 39 openAddress openSize initOffset offset
    hOrder hBound hInitOffset hOffset
  have hWords := congrArg Int64.toBitVec hEqual.symm
  simpa only [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.ofNat_add, BitVec.add_assoc] using hWords

end Mochi.Machine.Mmap
