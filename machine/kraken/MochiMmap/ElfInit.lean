import MochiMmap.InitBytes
import MochiMmap.ElfText

namespace Mochi.Machine.Mmap
namespace Elf

/-- Checked whole-ELF placement supplies the complete actual initializer body. -/
theorem init_from_elf
    (b : Input) (name : List UInt8) (symtab symbol load : Nat) (p : Placement) (bias : Nat)
    (hSymbol : locateSymbol b name symtab symbol load = some p)
    (execute : MachineState → Effects)
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (inputs : InitInputs execute callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (hBase : base=Int64.ofNat (bias+p.virtualAddress))
    (hText : TextLoaded b p.textOffset p.textAddress p.textSize bias d.dmem)
    (hCount : 39 ≤ p.size)
    (hCode : b.slice p.fileOffset 39=initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd)
    (htForeach : foreachEntry = base+15+rel32Offset fa fb fc fd)
    (htFinalizer : finalizerEntry = base+22+rel32Offset za zb zc zd)
    (htCall : entry = base+27+rel32Offset ca cb cc cd)
    (htSlot : slot = base+34+rel32Offset sa sb sc sd) :
    runsWith execute stop
      (fun t => ∃ classPointer : UInt64,
        ByteReturn callerOwned d classPointer.toUInt8 t ∧ t.data.regs.rax = classPointer ∧
        Mem.loadInt t.data.dmem slot.toBitVec 8 = some classPointer.toNat ∧
        ExternalClassMemory t.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64)
      9 ⟨d,base⟩ := by
  have hc := symbol_prefix_loaded b name symtab symbol load p bias 39 d.dmem hSymbol hText hCount
  have hBytes : BytesAt d.dmem base.toBitVec
      (initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd) := by
    simpa only [hBase,Int64.toBitVec_ofNat',hCode] using hc
  exact inputs.complete_bytes execute callerOwned preserved preResources available runtime d
    base foreachEntry finalizerEntry entry slot stop fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd
    hBytes htForeach htFinalizer htCall htSlot

end Elf
end Mochi.Machine.Mmap
