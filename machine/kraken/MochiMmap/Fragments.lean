import MochiMmap.Stack

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A loaded byte sequence supplies each of its bounded contiguous fragments. -/
theorem bytesAt_fragment {mem : DataMem} (address : BitVec 64) (full part : List UInt8)
    (offset : Nat) (hfull : BytesAt mem address full)
    (hpart : (full.drop offset).take part.length = part)
    (hfit : offset+part.length ≤ full.length) :
    BytesAt mem (address+BitVec.ofNat 64 offset) part := by
  intro i hi
  have hindex : offset+i < full.length := by omega
  have hget := hfull (offset+i) hindex
  have hbytes := congrArg (fun bs : List UInt8 => bs[i]?) hpart
  rw [List.getElem?_take_of_lt hi,List.getElem?_drop] at hbytes
  have hvalue : full[offset+i]! = part[i]! := by
    rw [getElem!_pos full (offset+i) hindex,getElem!_pos part i hi]
    exact Option.some.inj (by simpa only [List.getElem?_eq_getElem hindex,List.getElem?_eq_getElem hi] using hbytes)
  rw [BitVec.add_assoc,←BitVec.ofNat_add,hget,hvalue]

theorem bytesAt_fragment_at {mem : DataMem} (base : Int64) (start offset : Nat)
    (full part : List UInt8) (hfull : BytesAt mem (base+.ofNat start).toBitVec full)
    (hpart : (full.drop offset).take part.length = part)
    (hfit : offset+part.length ≤ full.length) :
    BytesAt mem (base+.ofNat (start+offset)).toBitVec part := by
  have ha : (base+.ofNat start).toBitVec+BitVec.ofNat 64 offset =
      (base+.ofNat (start+offset)).toBitVec := by
    simp only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc]
  rw [←ha]
  generalize haddress : (base+.ofNat start).toBitVec = address at hfull ⊢
  exact bytesAt_fragment (mem := mem) address full part offset hfull hpart hfit

end Mochi.Machine.Mmap
