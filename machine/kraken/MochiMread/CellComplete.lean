import MochiMread.CellBounds

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
attribute [local irreducible] returns returnsWith

/-- Every compiled cell helper path returns the guarded Lean value under the caller's overflow check. -/
theorem cell_part_refines (bytes : ByteArray) (d : MachineData) (payload : UInt64)
    (mapped : MappedBuffer d.dmem d.regs.rdi payload bytes) (base stop helperPC : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt d.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,27,30,32,34] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (guard : d.regs.rsi.toNat ≤ (2^64-1-16)/8)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 11 ⟨d,base⟩ := by
  by_cases short : bytes.size ≤ 7
  · have completed := cell_part_short_refines bytes d payload mapped base stop code (by
      intro offset member
      apply outside offset
      simp at member ⊢
      omega) short returnWord
    have execution : returnsWith fetch stop
        (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 5 ⟨d,base⟩ := by
      simpa only [returnsWith_base] using completed
    simpa only [returnsWith_base] using returnsWith_fuel_mono (m := 11) (by decide) execution
  · by_cases bounded : 16+8*d.regs.rsi.toNat+8 ≤ bytes.size
    · exact cell_part_valid_refines bytes d payload mapped base stop helperPC code helper target (by
        intro offset member
        apply outside offset
        simp at member ⊢
        omega) helperOutside bounded returnWord
    · have completed := cell_part_past_refines bytes d payload mapped base stop code (by
        intro offset member
        apply outside offset
        simp at member ⊢
        omega) (by omega) guard (by omega) returnWord
      have execution : returnsWith fetch stop
          (U8Result d (Mochi.Disk.R2.Read.cell bytes d.regs.rsi.toNat).toUInt64) 9 ⟨d,base⟩ := by
        simpa only [returnsWith_base] using completed
      simpa only [returnsWith_base] using returnsWith_fuel_mono (m := 11) (by decide) execution

end Mochi.Machine.Mread
