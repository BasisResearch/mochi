import MochiMmap.MmapResources
import MochiMmap.ElfFragment

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- Native mmap ABI and caller resources, with every C byte, target and step derived separately. -/
structure MmapRuntimeResources (owned : BitVec 64 → Prop)
    (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32) where
  available : MachineData → Prop
  live : MachineData → Prop
  errnoAddress : UInt64
  runtime : MachineState → Effects
  entry : Int64
  oldCall : Int
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall
  hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  hResultOwned : ∀ i, i < 10 → owned ((pc+26).toBitVec+BitVec.ofNat 64 i)
  havailable : ∀ af : Bool, available (nearCallData (mmapArgsData d af) (pc+26))
  halign : (nearCallData d (pc+26)).regs.rsp.toNat % 16 = 8
  hsize : d.regs.r12.toNat = bytes.size
  hfd : d.regs.rbx.toUInt32 = fd
  hcontract : LibcMmapContract owned available live errnoAddress bytes fd entry runtime
  hLiveFrame : ∀ e newer : MachineData, newer.dmem = e.dmem →
      newer.regs.rsp = e.regs.rsp → live e → live newer

/-- The complete ELF and fixed fetched model supply every mmap C-code premise. -/
theorem MmapRuntimeResources.from_elf {World : Type}
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (fsBase : BitVec 64)
    (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32)
    (resources : MmapRuntimeResources owned d pc bytes fd)
    (a b c z : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+argsOffset))
    (hCount : argsOffset+36 ≤ placement.size)
    (hArgs : image.slice (placement.fileOffset+argsOffset) 21=mmapArgsBytes)
    (hCall : image.slice (placement.fileOffset+(argsOffset+21)) 5=[0xe8,a,b,c,z])
    (hResult : image.slice (placement.fileOffset+(argsOffset+26)) 10=mmapResultBytes large)
    (hTarget : resources.entry=pc+26+rel32Offset a b c z)
    (hExternalCode : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNativeCode : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hExternalEntry : isExternal resources.entry=false)
    (hNativeEntry : native resources.entry=some resources.runtime)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu (constructorCpu fsBase isExternal native) external)
      (fun t => ∃ af : Bool,
        t.cpu.pc=(if t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64
          then mmapResultTarget large (pc+26) else pc+36) ∧
        LibcMmapReturn owned resources.live resources.errnoAddress bytes
          (nearCallData (mmapArgsData d af) (pc+26)) t.cpu ∧
        t.cpu.data.status.zf=(t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64) ∧
        t.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 36) :
      Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hRawArgs := Elf.symbol_fragment_loaded image name symtab symbol load placement bias argsOffset 21 d.dmem
    hSymbol hText (by omega)
  have hRawCall := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+21) 5 d.dmem
    hSymbol hText (by omega)
  have hRawResult := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+26) 10 d.dmem
    hSymbol hText (by omega)
  have hBytesArgs : BytesAt d.dmem pc.toBitVec mmapArgsBytes := by
    simpa only [hBase,Int64.toBitVec_ofNat',hArgs] using hRawArgs
  have hBytesCall : BytesAt d.dmem (pc+21).toBitVec [0xe8,a,b,c,z] := by
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',hCall,BitVec.ofNat_add,BitVec.add_assoc,
      show (21 : Int64).toBitVec=BitVec.ofNat 64 21 by rfl] using hRawCall
  have hBytesResult : BytesAt d.dmem (pc+26).toBitVec (mmapResultBytes large) := by
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',hResult,BitVec.ofNat_add,BitVec.add_assoc,
      show (26 : Int64).toBitVec=BitVec.ofNat 64 26 by rfl] using hRawResult
  have hDistinct : resources.entry ≠ pc+26 := by
    intro hEntry
    have hNone := hNativeCode (pc+26) (by
      simpa only [show (Int64.ofNat 26 : Int64)=26 by rfl] using hScope 26 (by decide))
    rw [←hEntry,hNativeEntry] at hNone
    contradiction
  let physical : MmapResources owned large d pc bytes fd := {
    available := resources.available
    live := resources.live
    errnoAddress := resources.errnoAddress
    runtime := resources.runtime
    entry := resources.entry
    oldCall := resources.oldCall
    hslot := resources.hslot
    hseparate := resources.hseparate
    hResultOwned := resources.hResultOwned
    havailable := resources.havailable
    halign := resources.halign
    hsize := resources.hsize
    hfd := resources.hfd
    hcontract := resources.hcontract
    hLiveFrame := resources.hLiveFrame
    a := a
    b := b
    c := c
    z := z
    hcArgs := hBytesArgs
    hcCall := hBytesCall
    hcResult := hBytesResult
    ht := hTarget
    hReturnDistinct := hDistinct
  }
  apply physical.classify image bias fsBase isExternal native owned large d pc bytes fd
    hExternalCode hNativeCode _ _ _ hExternalEntry hNativeEntry external world
  · intro offset hOffset
    exact hScope offset (by simp at hOffset; omega)
  · simpa only [show (Int64.ofNat 21 : Int64)=21 by rfl] using hScope 21 (by decide)
  · intro offset hOffset
    have hSmall : offset < 10 := by simp at hOffset; omega
    have h := hScope (26+offset) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 26 : Int64)=26 by rfl] using h
end Mochi.Machine.Mmap
