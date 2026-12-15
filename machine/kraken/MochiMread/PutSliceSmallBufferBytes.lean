import MochiMread.PutSliceSmallBytes

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Adjacent represented fragments form their exact concatenated logical output. -/
theorem put_slice_buffer_append (mem : DataMem) (address : BitVec 64) (first second : List UInt8)
    (head : BytesAt mem address first)
    (tail : BytesAt mem (address+BitVec.ofNat 64 first.length) second) :
    BytesAt mem address (first++second) := by
  intro index bounded
  by_cases before : index<first.length
  · simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_left before] using head index before
  · have later : first.length≤index := by omega
    have inside : index-first.length<second.length := by
      simp only [List.length_append] at bounded
      omega
    have position : first.length+(index-first.length)=index := by omega
    have value := tail (index-first.length) inside
    rw [BitVec.add_assoc,←BitVec.ofNat_add,position] at value
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_append_right later] using value

/-- The physical count word is separated from every byte of the complete output buffer. -/
theorem put_slice_count_buffer_disjoint (base : Int64) (index slot : Nat)
    (bufferBound : index<65536) (countBound : slot<8) :
    (base+2119808).toBitVec+BitVec.ofNat 64 index≠(base+2119776).toBitVec+BitVec.ofNat 64 slot := by
  intro same
  have equal : base.toBitVec+BitVec.ofNat 64 (2119808+index)=
      base.toBitVec+BitVec.ofNat 64 (2119776+slot) := by
    simpa only [Int64.toBitVec_add,
      show (2119808 : Int64).toBitVec=2119808#64 by rfl,
      show (2119776 : Int64).toBitVec=2119776#64 by rfl,
      BitVec.ofNat_add,show BitVec.ofNat 64 2119808=2119808#64 by rfl,
      show BitVec.ofNat 64 2119776=2119776#64 by rfl,BitVec.add_assoc] using same
  have offsets := (BitVec.add_right_inj base.toBitVec).mp equal
  have numbers := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat] at numbers
  omega

/-- The actual final count store retains every byte of the joined pending output. -/
theorem put_slice_count_store_buffer (mem : DataMem) (base : Int64) (word : Int) (bytes : List UInt8)
    (bounded : bytes.length≤65536) (loaded : BytesAt mem (base+2119808).toBitVec bytes) :
    BytesAt (Mem.storeInt mem (base+2119776).toBitVec 8 word) (base+2119808).toBitVec bytes := by
  intro index inside
  have retained := Mem.get?_storeInt_of_ne mem (base+2119776).toBitVec
    ((base+2119808).toBitVec+BitVec.ofNat 64 index) 8 word
    (fun slot small => put_slice_count_buffer_disjoint base index slot (by omega) small)
  exact retained.trans (loaded index inside)

end Mochi.Machine.Mread
