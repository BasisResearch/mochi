import MochiMmap.ElfText
import MochiMmap.U8Spec
import MochiMmap.Size

namespace Mochi.Machine.Mmap.Elf

/-- Checked ELF placement and current text bytes supply the code premise of
the existing u8 refinement, at its relocated virtual address. -/
theorem u8_refines_elf (b : Input) (name : List UInt8)
    (symtab symbol load : Nat) (p : Placement) (bias : Nat)
    (hSymbol : locateSymbol b name symtab symbol load = some p)
    (hCount : u8Bytes.length ≤ p.size)
    (hCode : b.slice p.fileOffset u8Bytes.length = u8Bytes)
    (m : Mochi.Disk.Mmap) (i : Nat) (d : MachineData)
    (stop : Int64) (map payload : UInt64)
    (hText : TextLoaded b p.textOffset p.textAddress p.textSize bias d.dmem)
    (hs : OutsideAt (Int64.ofNat (bias + p.virtualAddress)) stop)
    (hm : Represents m d map payload) (ha : NatArgument i d.regs.rsi)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d (m.u8 i).toUInt64) 28
      ⟨d, Int64.ofNat (bias + p.virtualAddress)⟩ := by
  have hc := symbol_prefix_loaded b name symtab symbol load p bias
    u8Bytes.length d.dmem hSymbol hText hCount
  apply u8_refines_at m i d (Int64.ofNat (bias + p.virtualAddress)) stop map payload
  · simpa only [hCode, Int64.toBitVec_ofNat'] using hc
  · exact hs
  · exact hm
  · exact ha
  · exact hret

/-- Checked ELF placement supplies the existing compiled size refinement. -/
theorem size_refines_elf (b : Input) (name : List UInt8)
    (symtab symbol load : Nat) (p : Placement) (bias : Nat)
    (hSymbol : locateSymbol b name symtab symbol load = some p)
    (hCount : sizeBytes.length ≤ p.size)
    (hCode : b.slice p.fileOffset sizeBytes.length = sizeBytes)
    (m : Mochi.Disk.Mmap) (d : MachineData)
    (stop : Int64) (map payload : UInt64)
    (hText : TextLoaded b p.textOffset p.textAddress p.textSize bias d.dmem)
    (hs : OutsideAt (Int64.ofNat (bias + p.virtualAddress)) stop)
    (hm : Represents m d map payload)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returns stop (U8Result d (m.size.toUInt64 + m.size.toUInt64 + 1)) 16
      ⟨d, Int64.ofNat (bias + p.virtualAddress)⟩ := by
  have hc := symbol_prefix_loaded b name symtab symbol load p bias
    sizeBytes.length d.dmem hSymbol hText hCount
  apply size_refines m d (Int64.ofNat (bias + p.virtualAddress)) stop map payload
  · simpa only [hCode, Int64.toBitVec_ofNat'] using hc
  · exact hs
  · exact hm
  · exact hret

end Mochi.Machine.Mmap.Elf
