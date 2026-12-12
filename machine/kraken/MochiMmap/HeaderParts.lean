import MochiMmap.HeaderBytes
import MochiMmap.Fragments

namespace Mochi.Machine.Mmap

theorem vex_header_parts {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+58).toBitVec vexHeaderBytes) :
    BytesAt mem (base+58).toBitVec vectorMovqBytes ∧
    BytesAt mem (base+63).toBitVec headerCountBytes ∧
    BytesAt mem (base+69).toBitVec headerPointerBytes ∧
    BytesAt mem (base+72).toBitVec vectorUnpackBytes ∧
    BytesAt mem (base+76).toBitVec headerTagValueBytes ∧
    BytesAt mem (base+81).toBitVec headerTagStoreBytes ∧
    BytesAt mem (base+85).toBitVec vectorStoreBytes := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [show (58+0:Nat)=58 by rfl,show (.ofNat 58 : Int64)=58 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 0 vexHeaderBytes vectorMovqBytes hc (by decide) (by decide)
  · simpa only [show (58+5:Nat)=63 by rfl,show (.ofNat 63 : Int64)=63 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 5 vexHeaderBytes headerCountBytes hc (by decide) (by decide)
  · simpa only [show (58+11:Nat)=69 by rfl,show (.ofNat 69 : Int64)=69 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 11 vexHeaderBytes headerPointerBytes hc (by decide) (by decide)
  · simpa only [show (58+14:Nat)=72 by rfl,show (.ofNat 72 : Int64)=72 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 14 vexHeaderBytes vectorUnpackBytes hc (by decide) (by decide)
  · simpa only [show (58+18:Nat)=76 by rfl,show (.ofNat 76 : Int64)=76 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 18 vexHeaderBytes headerTagValueBytes hc (by decide) (by decide)
  · simpa only [show (58+23:Nat)=81 by rfl,show (.ofNat 81 : Int64)=81 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 23 vexHeaderBytes headerTagStoreBytes hc (by decide) (by decide)
  · simpa only [show (58+27:Nat)=85 by rfl,show (.ofNat 85 : Int64)=85 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 27 vexHeaderBytes vectorStoreBytes hc (by decide) (by decide)

theorem legacy_header_parts {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+58).toBitVec legacyHeaderBytes) :
    BytesAt mem (base+58).toBitVec legacyMovqBytes ∧
    BytesAt mem (base+63).toBitVec headerCountBytes ∧
    BytesAt mem (base+69).toBitVec headerPointerBytes ∧
    BytesAt mem (base+72).toBitVec legacyUnpackBytes ∧
    BytesAt mem (base+76).toBitVec headerTagValueBytes ∧
    BytesAt mem (base+81).toBitVec headerTagStoreBytes ∧
    BytesAt mem (base+85).toBitVec legacyStoreBytes := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [show (58+0:Nat)=58 by rfl,show (.ofNat 58 : Int64)=58 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 0 legacyHeaderBytes legacyMovqBytes hc (by decide) (by decide)
  · simpa only [show (58+5:Nat)=63 by rfl,show (.ofNat 63 : Int64)=63 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 5 legacyHeaderBytes headerCountBytes hc (by decide) (by decide)
  · simpa only [show (58+11:Nat)=69 by rfl,show (.ofNat 69 : Int64)=69 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 11 legacyHeaderBytes headerPointerBytes hc (by decide) (by decide)
  · simpa only [show (58+14:Nat)=72 by rfl,show (.ofNat 72 : Int64)=72 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 14 legacyHeaderBytes legacyUnpackBytes hc (by decide) (by decide)
  · simpa only [show (58+18:Nat)=76 by rfl,show (.ofNat 76 : Int64)=76 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 18 legacyHeaderBytes headerTagValueBytes hc (by decide) (by decide)
  · simpa only [show (58+23:Nat)=81 by rfl,show (.ofNat 81 : Int64)=81 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 23 legacyHeaderBytes headerTagStoreBytes hc (by decide) (by decide)
  · simpa only [show (58+27:Nat)=85 by rfl,show (.ofNat 85 : Int64)=85 by rfl] using
      bytesAt_fragment_at (mem := mem) base 58 27 legacyHeaderBytes legacyStoreBytes hc (by decide) (by decide)

end Mochi.Machine.Mmap
