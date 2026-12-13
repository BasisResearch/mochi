import MochiMmap.ElfInit
import MochiMmap.ShimCpu

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical callback stack, class-slot and native-registration resources without C-step premises. -/
structure InitRuntimeResources
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    where
  oldCall : Int
  oldSlot : Int
  word : Int
  hs : ∀ off : Nat, off < 39 → base+.ofNat off ≠ stop
  hsEntry : entry ≠ stop
  hcaller : ∀ p, callerOwned p → preserved p
  hresources : ∀ p, (preserved p ∨ ∃ j, j < 8 ∧ p = slot.toBitVec+BitVec.ofNat 64 j) → preResources p
  hcallSeparate : ∀ p, preResources p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp-16).toBitVec+BitVec.ofNat 64 j
  hslotSeparate : ∀ p, preserved p → ∀ j, j < 8 → p ≠ slot.toBitVec+BitVec.ofNat 64 j
  hstoreOwned : ∀ j, j < 7 → preserved ((base+27).toBitVec+BitVec.ofNat 64 j)
  hreturnOwned : ∀ j, j < initReturnBytes.length → preserved ((base+34).toBitVec+BitVec.ofNat 64 j)
  hwordOwned : ∀ j, j < 8 → preserved (d.regs.rsp.toBitVec+BitVec.ofNat 64 j)
  hcallWord : Mem.loadInt d.dmem (d.regs.rsp-16).toBitVec 8 = some oldCall
  hslotWord : Mem.loadInt d.dmem slot.toBitVec 8 = some oldSlot
  hword : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word
  hreturn : BitVec.ofInt 64 word = stop.toBitVec
  halign : d.regs.rsp.toNat % 16 = 8
  havailable : ∀ e : MachineData,
      (∀ p, preResources p → e.dmem.get? p = d.dmem.get? p) →
      e.regs.rsp = d.regs.rsp-16 → e.regs.rdi = finalizerEntry.toUInt64 →
      e.regs.rsi = foreachEntry.toUInt64 → available e
  hcontract : RegisterClassContract
      (fun p => preserved p ∨ ∃ j, j < 8 ∧ p = slot.toBitVec+BitVec.ofNat 64 j)
      available entry runtime

/-- Static decoder/native bindings instantiate every old initializer code equation. -/
def InitRuntimeResources.inputs
    (image : Elf.Input) (bias : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (resources : InitRuntimeResources callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop)
    (hScope : ∀ offset, offset < 39 → Elf.ShimAddress image bias (base+.ofNat offset))
    (hScalar : ∀ offset, offset < 39 → isScalar (base+.ofNat offset)=true)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    (hEntryExternal : isExternal entry=false) (hEntryNative : native entry=some runtime)
    : InitInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
      callerOwned preserved preResources available runtime d base foreachEntry finalizerEntry entry slot stop := {
  oldCall := resources.oldCall
  oldSlot := resources.oldSlot
  word := resources.word
  hs := resources.hs
  hsEntry := resources.hsEntry
  hcaller := resources.hcaller
  hresources := resources.hresources
  hcallSeparate := resources.hcallSeparate
  hslotSeparate := resources.hslotSeparate
  hstoreOwned := resources.hstoreOwned
  hreturnOwned := resources.hreturnOwned
  hwordOwned := resources.hwordOwned
  hcallWord := resources.hcallWord
  hslotWord := resources.hslotWord
  hword := resources.hword
  hreturn := resources.hreturn
  halign := resources.halign
  havailable := resources.havailable
  hcontract := resources.hcontract
  hcode := shimCpu_initializer image bias fsBase isScalar isExternal native base hScope hScalar hExternal hNative
  hruntime := fun e => shimCpu_native fsBase isScalar isExternal native ⟨e,entry⟩ runtime hEntryExternal hEntryNative
}

/-- Every initializer C byte and instruction equation comes from the full ELF and
its scalar decoder binding, retaining the existing native registration contract. -/
theorem InitRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement) (bias : Nat)
    (fsBase : BitVec 64) (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (resources : InitRuntimeResources callerOwned preserved preResources available runtime d
      base foreachEntry finalizerEntry entry slot stop)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : 39 ≤ placement.size)
    (hCode : image.slice placement.fileOffset 39=initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd)
    (htForeach : foreachEntry=base+15+rel32Offset fa fb fc fd)
    (htFinalizer : finalizerEntry=base+22+rel32Offset za zb zc zd)
    (htCall : entry=base+27+rel32Offset ca cb cc cd)
    (htSlot : slot=base+34+rel32Offset sa sb sc sd)
    (hScalar : ∀ offset, offset < 39 → isScalar (base+.ofNat offset)=true)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    (hEntryExternal : isExternal entry=false) (hEntryNative : native entry=some runtime) :
    runsWith (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) stop
      (fun t => ∃ classPointer : UInt64,
        ByteReturn callerOwned d classPointer.toUInt8 t ∧ t.data.regs.rax=classPointer ∧
        Mem.loadInt t.data.dmem slot.toBitVec 8=some classPointer.toNat ∧
        ExternalClassMemory t.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64)
      9 ⟨d,base⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 39) :
      Elf.ShimAddress image bias (base+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol offset (by omega)
    simpa only [hBase,Int64.ofNat_add] using h
  let inputs := resources.inputs image bias fsBase isScalar isExternal native
    callerOwned preserved preResources available runtime d base foreachEntry finalizerEntry entry slot stop
    hScope hScalar hExternal hNative hEntryExternal hEntryNative
  exact Elf.init_from_elf image name symtab symbol load placement bias hSymbol
    (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) callerOwned preserved preResources available
    runtime d base foreachEntry finalizerEntry entry slot stop inputs
    fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd hBase hText hCount hCode
    htForeach htFinalizer htCall htSlot

end Mochi.Machine.Mmap