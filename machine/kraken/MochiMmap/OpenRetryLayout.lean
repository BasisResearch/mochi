import MochiMmap.OpenTag
import MochiMmap.CodeBoundary

namespace Mochi.Machine.Mmap

theorem open_retry_query_point (large : Bool) (pc callPC : Int64)
    (hcall : callPC = pc+.ofNat (if large then 11 else 10)) :
    callPC+11 = pc+.ofNat (if large then 22 else 21) := by
  rw [hcall]
  cases large <;> simp only [Bool.false_eq_true,↓reduceIte,Int64.add_assoc,
    show (Int64.ofNat 10+11 : Int64)=Int64.ofNat 21 by decide,
    show (Int64.ofNat 11+11 : Int64)=Int64.ofNat 22 by decide]

theorem open_retry_point_ne (large : Bool) (pc callPC : Int64)
    (hcall : callPC = pc+.ofNat (if large then 11 else 10)) (off : Nat) (hoff : off < 32) :
    (callPC+11)+.ofNat off ≠ pc := by
  rw [open_retry_query_point large pc callPC hcall]
  cases large with
  | false =>
    have h := Ne.symm (code_offset_ne pc 0 (21+off) (by omega) (by omega))
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 0 : Int64)=0 by rfl,
      Int64.add_zero,Bool.false_eq_true,↓reduceIte] using h
  | true =>
    have h := Ne.symm (code_offset_ne pc 0 (22+off) (by omega) (by omega))
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 0 : Int64)=0 by rfl,
      Int64.add_zero,↓reduceIte] using h

/-- Both emitted string-tag branches return to the same open argument entry. -/
theorem open_retry_tag_target (large : Bool) (pc callPC : Int64)
    (hcall : callPC = pc+.ofNat (if large then 11 else 10)) :
    openTagTarget large ((callPC+11)+16) = pc := by
  rw [open_retry_query_point large pc callPC hcall]
  cases large <;> simp only [openTagTarget,Bool.false_eq_true,↓reduceIte,
    Int64.sub_eq_add_neg,Int64.add_assoc,
    show (Int64.ofNat 21+(16+ -Int64.ofNat 37) : Int64)=0 by decide,
    show (Int64.ofNat 22+(16+ -Int64.ofNat 38) : Int64)=0 by decide,
    Int64.add_zero]

end Mochi.Machine.Mmap
