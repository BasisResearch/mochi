import MochiMread.TextPacked

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The exact native words and signed-cell flag form the unchanged pure packed span. -/
theorem text_packed_span_value (data : MachineData) :
    ((textPackedWordsData data).regs.rdx.toNat,(textPackedWordsData data).regs.r9.toNat,
      data.regs.rdi.toBitVec.msb)=Mochi.Disk.R2.Read.spanOf data.regs.rdi.toNat := by
  apply Prod.ext
  · exact text_cell_offset_word data.regs.rdi
  · apply Prod.ext
    · change (((((data.regs.rdi.toBitVec >>> 37).take 32) &&& 33554431#32).setWidth 64).toNat)=_
      rw [BitVec.toNat_setWidth_of_le (by decide : 32≤64)]
      have low : (data.regs.rdi.toBitVec >>> 37).take 32=
          (data.regs.rdi.toBitVec >>> 37).setWidth 32 := by
        rw [BitVec.take,←BitVec.setWidth_ushiftRight_eq_extractLsb,BitVec.ushiftRight_zero]
      rw [low]
      exact text_cell_length_word data.regs.rdi
    · exact text_cell_latin_flag data.regs.rdi

theorem text_packed_words_refine_old (tables : Mochi.Disk.R2.Read.T) (data : MachineData)
    (output : ByteArray) (packed : data.regs.rdi.toBitVec.getLsbD 62=false) :
    (Mochi.Disk.R2.Read.spanAt tables data.regs.rdi.toNat).run output=
      (Except.ok ((textPackedWordsData data).regs.rdx.toNat,(textPackedWordsData data).regs.r9.toNat,
        data.regs.rdi.toBitVec.msb),output) := by
  rw [text_packed_span_spec tables data.regs.rdi output packed,←text_packed_span_value data]

end Mochi.Machine.Mread
