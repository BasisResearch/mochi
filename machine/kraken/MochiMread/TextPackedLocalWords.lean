import MochiMread.TextPackedLatinResult

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem text_packed_offset_word (data : MachineData) :
    Mem.loadInt (textPackedData data).dmem data.regs.rsp.toBitVec 8=
      some ((textPackedWordsData data).regs.rdx.toNat : Int) := by
  let words := textPackedWordsData data
  let first := Mem.storeInt data.dmem data.regs.rsp.toBitVec 8 words.regs.rdx.toBitVec.toInt
  have kept := load_store_offsets_disjoint first data.regs.rsp.toBitVec 8 0 8 8
    words.regs.r9.toBitVec.toInt (by decide) (by decide) (by decide)
  have retained : Mem.loadInt (Mem.storeInt first (data.regs.rsp+8).toBitVec 8
      words.regs.r9.toBitVec.toInt) data.regs.rsp.toBitVec 8=
      Mem.loadInt first data.regs.rsp.toBitVec 8 := by
    simpa only [UInt64.toBitVec_add,show (8 : UInt64).toBitVec=8#64 by rfl,
      show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using kept
  change Mem.loadInt (Mem.storeInt first (data.regs.rsp+8).toBitVec 8
    words.regs.r9.toBitVec.toInt) data.regs.rsp.toBitVec 8=_
  rw [retained]
  exact load_stored_u64 data.dmem data.regs.rsp.toBitVec words.regs.rdx.toBitVec

theorem text_packed_length_word (data : MachineData) :
    Mem.loadInt (textPackedData data).dmem (data.regs.rsp+8).toBitVec 8=
      some ((textPackedWordsData data).regs.r9.toNat : Int) :=
  load_stored_u64 _ _ _

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_packed_offset_word
#print axioms Mochi.Machine.Mread.text_packed_length_word
