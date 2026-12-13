import MochiMmap.MmapShim
import MochiMmap.HeaderScope

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Fetched mmap classification is preserved when the emitted sites and native entry agree. -/
def MmapWorldInputs.retarget
    (cpuBefore cpuAfter : MachineState → Option Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32)
    (inputs : MmapWorldInputs cpuBefore owned large fsBase d pc bytes fd)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 36 →
      optionalCpuEngine cpuAfter ⟨e,pc+.ofNat offset⟩=optionalCpuEngine cpuBefore ⟨e,pc+.ofNat offset⟩)
    (hRuntime : ∀ e : MachineData,
      optionalCpuEngine cpuAfter ⟨e,inputs.entry⟩=optionalCpuEngine cpuBefore ⟨e,inputs.entry⟩) :
    MmapWorldInputs cpuAfter owned large fsBase d pc bytes fd := by
  refine {
    available := inputs.available
    live := inputs.live
    errnoAddress := inputs.errnoAddress
    runtime := inputs.runtime
    entry := inputs.entry
    a := inputs.a
    b := inputs.b
    c := inputs.c
    z := inputs.z
    oldCall := inputs.oldCall
    hcodeArgs := ?_
    hcodeCall := ?_
    hruntime := ?_
    hcodeResult := ?_
    hcArgs := inputs.hcArgs
    hcCall := inputs.hcCall
    hcResult := inputs.hcResult
    ht := inputs.ht
    hslot := inputs.hslot
    hseparate := inputs.hseparate
    hResultOwned := inputs.hResultOwned
    havailable := inputs.havailable
    halign := inputs.halign
    hsize := inputs.hsize
    hfd := inputs.hfd
    hcontract := inputs.hcontract
    hLiveFrame := inputs.hLiveFrame
    hReturnDistinct := inputs.hReturnDistinct
  }
  · intro e offset hOffset hBytes
    have small : offset < 36 := by simp at hOffset; omega
    exact (hWindow e offset small).trans (inputs.hcodeArgs e offset hOffset hBytes)
  · intro e hBytes
    have h := hWindow e 21 (by decide)
    rw [show (Int64.ofNat 21 : Int64)=21 by rfl] at h
    exact h.trans (inputs.hcodeCall e hBytes)
  · intro e
    exact (hRuntime e).trans (inputs.hruntime e)
  · intro e offset hOffset hBytes
    have small : 26+offset < 36 := by simp at hOffset; omega
    have h := hWindow e (26+offset) small
    have point : pc+.ofNat (26+offset)=(pc+26)+.ofNat offset := by
      simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 26 : Int64)=26 by rfl]
    rw [point] at h
    exact h.trans (inputs.hcodeResult e offset hOffset hBytes)

/-- The existing whole-ELF mmap resource derivation also supplies the original input record. -/
def MmapRuntimeResources.shim_inputs_from_elf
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
 :
    MmapWorldInputs (shimCpu fsBase isScalar isExternal native) owned large fsBase d pc bytes fd := by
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
  apply physical.shimInputs image bias fsBase isScalar isExternal native owned large d pc bytes fd
    hExternalCode hNativeCode hScalar _ _ _ hExternalEntry hNativeEntry
  · intro offset hOffset
    exact hScope offset (by simp at hOffset; omega)
  · simpa only [show (Int64.ofNat 21 : Int64)=21 by rfl] using hScope 21 (by decide)
  · intro offset hOffset
    have hSmall : offset < 10 := by simp at hOffset; omega
    have h := hScope (26+offset) (by omega)
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 26 : Int64)=26 by rfl] using h

end Mochi.Machine.Mmap

