import MochiMmap.HeaderCpu
import MochiMmap.ElfGlobals

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- An earlier linked entry remains outside a later instruction window at every relocation. -/
theorem instructionWindow_relocated_before (bias entry address length : Nat)
    (hOrder : entry+1 ≤ address) (hBound : address+length ≤ 2^64) :
    instructionWindow (Int64.ofNat (bias+address)) (Int64.ofNat (bias+entry)) length=false := by
  apply instructionWindow_outside
  intro offset hOffset hEqual
  have hDifferent := Elf.relocated_ranges_ne bias entry 1 address length 0 offset
    hOrder hBound (by decide) hOffset
  apply hDifferent
  have hWords := congrArg Int64.toBitVec hEqual
  simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_zero,
    show (BitVec.ofNat 64 0)=0#64 by rfl] using hWords

/-- A later linked entry remains outside an earlier instruction window at every relocation. -/
theorem instructionWindow_relocated_after (bias entry address length : Nat)
    (hOrder : address+length ≤ entry) (hBound : entry+1 ≤ 2^64) :
    instructionWindow (Int64.ofNat (bias+address)) (Int64.ofNat (bias+entry)) length=false := by
  apply instructionWindow_outside
  intro offset hOffset hEqual
  have hDifferent := Elf.relocated_ranges_ne bias address length entry 1 offset 0
    hOrder hBound hOffset (by decide)
  apply hDifferent
  have hWords := congrArg Int64.toBitVec hEqual.symm
  simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_zero,
    show (BitVec.ofNat 64 0)=0#64 by rfl] using hWords

end Mochi.Machine.Mmap


