import MochiMmap.ShimCpu
import MochiMmap.ElfMmap

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- The checked C address spans and complete fetched engine discharge every mmap code premise. -/
def MmapResources.shimInputs
    (image : Elf.Input) (bias : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32)
    (resources : MmapResources owned large d pc bytes fd)
    (hExternalCode : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNativeCode : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hScalar : ∀ offset, offset < 36 → isScalar (pc+.ofNat offset)=false)
    (hArgsAddress : ∀ offset, offset ∈ [0,3,5,8,13,18] → Elf.ShimAddress image bias (pc+.ofNat offset))
    (hCallAddress : Elf.ShimAddress image bias (pc+21))
    (hResultAddress : ∀ offset, offset ∈ [0,4] → Elf.ShimAddress image bias ((pc+26)+.ofNat offset))
    (hExternalEntry : isExternal resources.entry=false)
    (hNativeEntry : native resources.entry=some resources.runtime)
    : MmapWorldInputs (shimCpu fsBase isScalar isExternal native) owned large fsBase d pc bytes fd := {
  available := resources.available
  live := resources.live
  errnoAddress := resources.errnoAddress
  runtime := resources.runtime
  entry := resources.entry
  a := resources.a
  b := resources.b
  c := resources.c
  z := resources.z
  oldCall := resources.oldCall
  hcArgs := resources.hcArgs
  hcCall := resources.hcCall
  hcResult := resources.hcResult
  ht := resources.ht
  hslot := resources.hslot
  hseparate := resources.hseparate
  hResultOwned := resources.hResultOwned
  havailable := resources.havailable
  halign := resources.halign
  hsize := resources.hsize
  hfd := resources.hfd
  hcontract := resources.hcontract
  hLiveFrame := resources.hLiveFrame
  hReturnDistinct := resources.hReturnDistinct
  hcodeArgs := by
    intro e offset hOffset hBytes
    have hBound : offset < 36 := by simp at hOffset; omega
    rw [shimCpu_mixed fsBase isScalar isExternal native ⟨e,pc+.ofNat offset⟩
      (hScalar offset hBound) (hExternalCode _ (hArgsAddress offset hOffset))
      (hNativeCode _ (hArgsAddress offset hOffset))]
    exact mmap_args_constructor_engine (fetchG fsBase) e pc offset hBytes hOffset
  hcodeCall := by
    intro e hBytes
    have hMode : isScalar (pc+21)=false := by
      simpa only [show (Int64.ofNat 21 : Int64)=21 by rfl] using hScalar 21 (by decide)
    rw [shimCpu_mixed fsBase isScalar isExternal native ⟨e,pc+21⟩
      hMode (hExternalCode _ hCallAddress) (hNativeCode _ hCallAddress)]
    apply constructor_call fsBase ⟨e,pc+21⟩
    simpa using hBytes 0 (by simp)
  hruntime := by
    intro e
    exact shimCpu_native fsBase isScalar isExternal native ⟨e,resources.entry⟩ resources.runtime hExternalEntry hNativeEntry
  hcodeResult := by
    intro e offset hOffset hBytes
    have hBound : 26+offset < 36 := by simp at hOffset; omega
    have hMode : isScalar ((pc+26)+.ofNat offset)=false := by
      simpa only [Int64.ofNat_add, Int64.add_assoc, show (Int64.ofNat 26 : Int64)=26 by rfl]
        using hScalar (26+offset) hBound
    rw [shimCpu_mixed fsBase isScalar isExternal native ⟨e,(pc+26)+.ofNat offset⟩
      hMode (hExternalCode _ (hResultAddress offset hOffset)) (hNativeCode _ (hResultAddress offset hOffset))]
    exact mmap_result_constructor_engine (fetchG fsBase) large e (pc+26) offset hBytes hOffset
}

/-- Both actual mmap outcomes execute from physical resources in the fixed fetched model. -/
theorem MmapResources.shimClassify {World : Type}
    (image : Elf.Input) (bias : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32)
    (resources : MmapResources owned large d pc bytes fd)
    (hExternalCode : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNativeCode : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hScalar : ∀ offset, offset < 36 → isScalar (pc+.ofNat offset)=false)
    (hArgsAddress : ∀ offset, offset ∈ [0,3,5,8,13,18] → Elf.ShimAddress image bias (pc+.ofNat offset))
    (hCallAddress : Elf.ShimAddress image bias (pc+21))
    (hResultAddress : ∀ offset, offset ∈ [0,4] → Elf.ShimAddress image bias ((pc+26)+.ofNat offset))
    (hExternalEntry : isExternal resources.entry=false)
    (hNativeEntry : native resources.entry=some resources.runtime)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu (shimCpu fsBase isScalar isExternal native) external)
      (fun t => ∃ af : Bool,
        t.cpu.pc=(if t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64
          then mmapResultTarget large (pc+26) else pc+36) ∧
        LibcMmapReturn owned resources.live resources.errnoAddress bytes
          (nearCallData (mmapArgsData d af) (pc+26)) t.cpu ∧
        t.cpu.data.status.zf=(t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64) ∧
        t.world=world) ⟨⟨d,pc⟩,world⟩ := by
  let inputs := resources.shimInputs image bias fsBase isScalar isExternal native owned large d pc bytes fd
    hExternalCode hNativeCode hScalar hArgsAddress hCallAddress hResultAddress hExternalEntry hNativeEntry
  exact inputs.classify (shimCpu fsBase isScalar isExternal native) owned large fsBase d pc bytes fd external world


/-- The complete ELF and fixed fetched model supply every mmap C-code premise. -/
theorem MmapRuntimeResources.shim_from_elf {World : Type}
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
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
    (hScalar : ∀ offset, offset < 36 → isScalar (pc+.ofNat offset)=false)
    (hExternalEntry : isExternal resources.entry=false)
    (hNativeEntry : native resources.entry=some resources.runtime)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu (shimCpu fsBase isScalar isExternal native) external)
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
  apply physical.shimClassify image bias fsBase isScalar isExternal native owned large d pc bytes fd
    hExternalCode hNativeCode hScalar _ _ _ hExternalEntry hNativeEntry external world
  · intro offset hOffset
    exact hScope offset (by simp at hOffset; omega)
  · simpa only [show (Int64.ofNat 21 : Int64)=21 by rfl] using hScope 21 (by decide)
  · intro offset hOffset
    have hSmall : offset < 10 := by simp at hOffset; omega
    have h := hScope (26+offset) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 26 : Int64)=26 by rfl] using h

end Mochi.Machine.Mmap