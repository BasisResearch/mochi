import MochiMmap.U8Scalar
import MochiMmap.Spec

namespace Mochi.Machine.Mmap

/-- Linux x86-64 Lean Nat arguments use an odd scalar word below 2^63 and an
aligned heap pointer for larger values. The object contents of a large Nat
are irrelevant to the mmap shim, which tests only its tag bit. -/
def NatArgument (n : Nat) (a : UInt64) : Prop :=
  if n < 2^63 then a.toNat = 2*n + 1 else a.toNat % 2 = 0

theorem NatArgument.even {n : Nat} {a : UInt64} (h : NatArgument n a) (hn : 2^63 ≤ n) :
    (a.toBitVec.take 32 &&& 1#32) = 0#32 := by
  have ha : a.toNat % 2 = 0 := by simpa [NatArgument, show ¬n < 2^63 by omega] using h
  apply BitVec.eq_of_toNat_eq
  simpa [BitVec.take, Nat.mod_mod_of_dvd, ha] using ha

/-- Refinement of the existing Lean accessor for every non-scalar index.
The file-size bound follows from a nonnegative Linux signed 64-bit st_size. -/
theorem u8_large_refines (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (stop : Int64)
    (hc : BytesAt d.dmem 0 u8Bytes) (hs : Outside stop)
    (htag : Mem.loadInt d.dmem (d.regs.rdi.toBitVec + 7#64) 1 = some 254)
    (hi : 2^63 ≤ i) (hsize : m.model.size < 2^63)
    (ha : NatArgument i d.regs.rsi)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d (m.u8 i).toUInt64) 28 ⟨d, 0⟩ := by
  have hbody : m.u8 i = 0 := by
    rw [u8_body]
    simp [getElem?_neg, show ¬ i < m.model.size by omega]
  rw [hbody]
  exact u8_even_returns d stop hc hs htag (ha.even hi) hret

/-- The scalar tag and the right shift recover the natural-number argument. -/
theorem NatArgument.scalar {n : Nat} {a : UInt64} (h : NatArgument n a) (hn : n < 2^63) :
    (a.toBitVec.take 32 &&& 1#32) = 1#32 ∧ (a.toBitVec >>> 1).toNat = n := by
  have ha : a.toNat = 2*n + 1 := by simpa [NatArgument, hn] using h
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.take, Nat.mod_mod_of_dvd, ha]
  · simp [Nat.shiftRight_eq_div_pow, ha]
    omega

/-- The live map's memory representation, with its byte values taken from the
existing opaque model. The representation is supplied by open and its lifetime
invariant. -/
def Represents (m : Mochi.Disk.Mmap) (d : MachineData) (map payload : UInt64) : Prop :=
  m.model.size < 2^63 ∧ MapMemory d.dmem d.regs.rdi map payload m.model.size.toUInt64
    (fun i => m.model[i.toNat]?.getD 0)

/-- Total correctness of the compiled u8 accessor for every natural-number
index, against the existing Lean body. -/
theorem u8_refines (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (stop : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem 0 u8Bytes) (hs : Outside stop)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d (m.u8 i).toUInt64) 28 ⟨d, 0⟩ := by
  by_cases hi : i < 2^63
  · obtain ⟨hodd, hindex⟩ := ha.scalar hi
    have hr := u8_odd_returns d stop map payload m.model.size.toUInt64
      (fun j => m.model[j.toNat]?.getD 0) hc hs hm.2 hodd hret
    have hmodelSize := hm.1
    have hsize : m.model.size.toUInt64.toNat = m.model.size := by
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    rw [hindex, hsize] at hr
    by_cases hbound : i < m.model.size
    · simpa [hbound, u8_body] using hr
    · simpa [hbound, u8_body, getElem?_neg] using hr
  · exact u8_large_refines m i d stop hc hs hm.2.tag (by omega) hm.1 ha hret

/-- The u8 refinement at any linked symbol address. -/
theorem u8_refines_at (m : Mochi.Disk.Mmap) (i : Nat)
    (d : MachineData) (base stop : Int64) (map payload : UInt64)
    (hc : BytesAt d.dmem base.toBitVec u8Bytes) (hs : OutsideAt base stop)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d (m.u8 i).toUInt64) 28 ⟨d, base⟩ := by
  by_cases hi : i < 2^63
  · obtain ⟨hodd, hindex⟩ := ha.scalar hi
    have hr := u8_odd_returns_at d base stop map payload m.model.size.toUInt64
      (fun j => m.model[j.toNat]?.getD 0) hc hs hm.2 hodd hret
    have hmodelSize := hm.1
    have hsize : m.model.size.toUInt64.toNat = m.model.size := by
      simp [Nat.toUInt64, Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    rw [hindex, hsize] at hr
    by_cases hbound : i < m.model.size
    · simpa [hbound, u8_body] using hr
    · simpa [hbound, u8_body, getElem?_neg] using hr
  · have hbody : m.u8 i = 0 := by
      rw [u8_body]
      simp [getElem?_neg, show ¬ i < m.model.size by have hsize := hm.1; omega]
    rw [hbody]
    simpa using u8_even_returns_at d base stop hc hs hm.2.tag (ha.even (by omega)) hret

end Mochi.Machine.Mmap
