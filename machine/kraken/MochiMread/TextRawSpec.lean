import MochiMread.TextPackedRefines

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- A successful raw span reduces the unchanged text action to its unchanged slice action. -/
theorem text_put_text_raw_spec (tables : Mochi.Disk.R2.Read.T) (cell offset length : Nat)
    (span : ∀ output : ByteArray, (Mochi.Disk.R2.Read.spanAt tables cell).run output=
      (Except.ok (offset,length,false),output)) :
    Mochi.Disk.R2.Read.putText tables cell=Mochi.Disk.R2.Read.putSlice tables.obj offset length := by
  have exactSpan : Mochi.Disk.R2.Read.spanAt tables cell=pure (offset,length,false) := by
    funext output
    exact span output
  rw [Mochi.Disk.R2.Read.putText,exactSpan]
  rfl

theorem text_put_text_packed_raw_spec (tables : Mochi.Disk.R2.Read.T) (data : MachineData)
    (packed : data.regs.rdi.toBitVec.getLsbD 62=false) (raw : data.regs.rdi.toBitVec.msb=false) :
    Mochi.Disk.R2.Read.putText tables data.regs.rdi.toNat=
      Mochi.Disk.R2.Read.putSlice tables.obj (textPackedWordsData data).regs.rdx.toNat
        (textPackedWordsData data).regs.r9.toNat := by
  apply text_put_text_raw_spec
  intro output
  simpa only [raw] using text_packed_words_refine_old tables data output packed

end Mochi.Machine.Mread
