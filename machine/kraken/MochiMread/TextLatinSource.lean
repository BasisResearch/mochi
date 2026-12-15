import MochiMread.TextLatinIterationWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem text_latin_source_byte (mem : DataMem) (origin : UInt64) (bytes : ByteArray) (index : Nat)
    (inside : index<bytes.size) (source : BytesAt mem origin.toBitVec bytes.toList) :
    Mem.loadInt mem (origin+UInt64.ofNat index).toBitVec 1=some (bytes[index].toNat : Int) := by
  have insideList : index<bytes.toList.length := by
    simpa only [Mochi.Impl.BA.length_toList] using inside
  have first := source index insideList
  change Mem.loadInt mem (origin.toBitVec+BitVec.ofNat 64 index) 1=some (bytes[index].toNat : Int)
  rw [Mem.loadInt_one,first,getElem!_pos bytes.toList index insideList,Mochi.Impl.BA.getElem_toList]
  rfl

theorem text_latin_source_advance (origin : UInt64) (index : Nat) :
    origin+UInt64.ofNat index+1=origin+UInt64.ofNat (index+1) := by
  apply UInt64.toBitVec_inj.mp
  change origin.toBitVec+BitVec.ofNat 64 index+1#64=origin.toBitVec+BitVec.ofNat 64 (index+1)
  simpa only [BitVec.ofNat_add] using BitVec.add_assoc origin.toBitVec (BitVec.ofNat 64 index) 1#64

theorem text_latin_current_slots (mem : DataMem) (base : Int64) (length : UInt64)
    (slots : TextLatinSlots mem base) (room : length.toNat≤65534) :
    ∃ first second : Int,
      Mem.loadInt mem ((base+2118240).toBitVec+length.toBitVec) 1=some first ∧
      Mem.loadInt mem ((base+2118240).toBitVec+(length+1).toBitVec) 1=some second := by
  obtain ⟨first,firstRead⟩ := slots length.toNat (by omega)
  obtain ⟨second,secondRead⟩ := slots (length+1).toNat (text_latin_next_count length room).2
  have firstBits : BitVec.ofNat 64 length.toNat=length.toBitVec := by
    simpa only [UInt64.toNat_toBitVec,BitVec.setWidth_eq] using BitVec.ofNat_toNat 64 length.toBitVec
  have secondBits : BitVec.ofNat 64 (length+1).toNat=(length+1).toBitVec := by
    simpa only [UInt64.toNat_toBitVec,BitVec.setWidth_eq] using BitVec.ofNat_toNat 64 (length+1).toBitVec
  exact ⟨first,second,by simpa only [firstBits] using firstRead,by simpa only [secondBits] using secondRead⟩

theorem text_latin_pending_word (pending : ByteArray) (bound : pending.size≤65536) :
    (UInt64.ofNat pending.size).toNat=pending.size ∧ (UInt64.ofNat pending.size).toNat≤65536 := by
  have exactSize : (UInt64.ofNat pending.size).toNat=pending.size := by
    change pending.size%2^64=pending.size
    apply Nat.mod_eq_of_lt
    omega
  exact ⟨exactSize,by rw [exactSize]; exact bound⟩

theorem text_latin_next_pending_bound (pending : ByteArray) (byte : UInt8) (room : pending.size≤65534) :
    (textLatinStep pending byte).size≤65536 := by
  have bound := (text_latin_step_size_bound pending byte).2
  omega

end Mochi.Machine.Mread
