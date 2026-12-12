import MochiMmap.SliceValue

namespace Mochi.Machine.Mmap

/-- The original mapped representation supplies every saved-header byte of
the original Lean slice, using the same clamp as the compiled helper. -/
theorem slice_header_source (m : Mochi.Disk.Mmap) (i n : Nat) (mem : DataMem)
    (object map payload size : UInt64)
    (hm : MapMemory mem object map payload size (fun j => m.model[j.toNat]?.getD 0))
    (hsize : size.toNat = m.model.size) (hbound : m.model.size < 2^63)
    (j : Nat) (hj : j < min (m.slice i n).size (16-min i m.model.size)) :
    Mem.loadInt mem (map.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64) 1 =
      some ((m.slice i n)[j]?.getD 0).toNat := by
  have hBsize := slice_size m i n
  have hindex : (BitVec.ofNat 64 (min i m.model.size+j)).toNat = min i m.model.size+j := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hr := hm.header (BitVec.ofNat 64 (min i m.model.size+j))
    (by rw [hindex,hsize]; omega) (by rw [hindex]; omega)
  simpa only [hindex,slice_byte m i n j (by omega)] using hr

/-- After the saved-header prefix, every remaining source byte is the exact
corresponding byte of the unchanged Lean slice in the mapped payload. -/
theorem slice_payload_source (m : Mochi.Disk.Mmap) (i n : Nat) (mem : DataMem)
    (object map payload size : UInt64)
    (hm : MapMemory mem object map payload size (fun j => m.model[j.toNat]?.getD 0))
    (hsize : size.toNat = m.model.size) (hbound : m.model.size < 2^63)
    (j : Nat) (hj : j < (m.slice i n).size-min (m.slice i n).size (16-min i m.model.size)) :
    Mem.loadInt mem
      (payload.toBitVec+BitVec.ofNat 64 (min i m.model.size+
        min (m.slice i n).size (16-min i m.model.size))+BitVec.ofNat 64 j) 1 =
      some ((m.slice i n)[min (m.slice i n).size (16-min i m.model.size)+j]?.getD 0).toNat := by
  let k := min (m.slice i n).size (16-min i m.model.size)
  have hBsize := slice_size m i n
  have hreadIndex : min i m.model.size+(k+j) < m.model.size := by dsimp only [k]; omega
  have hafter : 16 ≤ min i m.model.size+(k+j) := by dsimp only [k]; omega
  have hindex : (BitVec.ofNat 64 (min i m.model.size+(k+j))).toNat = min i m.model.size+(k+j) := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hr := hm.payloadByte (BitVec.ofNat 64 (min i m.model.size+(k+j)))
    (by rw [hindex,hsize]; exact hreadIndex) (by rw [hindex]; exact hafter)
  have haddr : payload.toBitVec+BitVec.ofNat 64 (min i m.model.size+k)+BitVec.ofNat 64 j =
      payload.toBitVec+BitVec.ofNat 64 (min i m.model.size+(k+j)) := by
    simp only [BitVec.ofNat_add,BitVec.add_assoc]
  change Mem.loadInt mem
    (payload.toBitVec+BitVec.ofNat 64 (min i m.model.size+k)+BitVec.ofNat 64 j) 1 = _
  rw [haddr]
  simpa only [hindex,slice_byte m i n (k+j) (by dsimp only [k]; omega)] using hr

end Mochi.Machine.Mmap
