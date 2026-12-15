import MochiMread.TextBitTest

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Fetch only the actual emitted register bit test. -/
def textBitTestFetch (mem : DataMem) (pc : Int64) : Bool :=
  mem.get? pc.toBitVec==some 0x48 &&
  mem.get? (pc.toBitVec+1#64)==some 0x0f &&
  mem.get? (pc.toBitVec+2#64)==some 0xba &&
  mem.get? (pc.toBitVec+3#64)==some 0xe7 &&
  mem.get? (pc.toBitVec+4#64)==some 0x3e

/-- The exact complete function quote establishes the native BT boundary. -/
theorem put_text_bit_test_fetch (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    textBitTestFetch mem (base+6)=true := by
  have read (index : Nat) (small : index<5) :
      mem.get? ((base+6).toBitVec+BitVec.ofNat 64 index)=some readerPutTextBytes[6+index]! := by
    have selected := code (6+index) (by change 6+index<447; omega)
    simpa only [Int64.toBitVec_add,show (6 : Int64).toBitVec=6#64 by rfl,
      BitVec.ofNat_add,show BitVec.ofNat 64 6=6#64 by rfl,BitVec.add_assoc] using selected
  have first : mem.get? (base+6).toBitVec=some readerPutTextBytes[6]! := by
    simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using read 0 (by decide)
  change mem.get? (base+6).toBitVec=some 0x48 at first
  simp only [textBitTestFetch,first,read 1 (by decide),read 2 (by decide),read 3 (by decide),read 4 (by decide)]
  rfl

end Mochi.Machine.Mread
