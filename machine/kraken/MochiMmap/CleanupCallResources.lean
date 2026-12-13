import MochiMmap.ErrorCleanupIO
import MochiMmap.ErrorRouteResources
import MochiMmap.ElfConstructorEntry

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical native close resources for the emitted cleanup CALL. -/
structure CleanupCloseRuntimeResources (owned : BitVec 64 → Prop) (d : MachineData) (pc stop : Int64) where
  available : MachineData → Prop
  live : MachineData → Prop
  fd : UInt32
  descriptor : d.regs.rbx.toUInt32=fd
  runtime : MachineState → Effects
  entry : Int64
  oldCall : Int
  distinct : entry ≠ stop
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData (closeArgsData d) ((pc+2)+5))
  aligned : (nearCallData (closeArgsData d) ((pc+2)+5)).regs.rsp.toNat % 16=8
  contract : LibcCloseContract owned available live fd entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i

/-- The checked ELF fixes argument preparation and native close dispatch. -/
theorem CleanupCloseRuntimeResources.continue_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (d : MachineData) (pc stop : Int64)
    (resources : CleanupCloseRuntimeResources owned d pc stop) (a b c z : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+argsOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : argsOffset+7 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+argsOffset) 2=closeArgsBytes)
    (hCallCode : image.slice (placement.fileOffset+(argsOffset+2)) 5=[0xe8,a,b,c,z])
    (hTarget : resources.entry=(pc+2)+5+rel32Offset a b c z)
    (hMode : ∀ offset, offset < 7 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hEntryExternal : isExternal resources.entry=false)
    (hEntryNative : native resources.entry=some resources.runtime)
    (fuel : Nat) (post : MachineState → Prop)
    (cont : ∀ t : MachineState, t.pc=(pc+2)+5 →
      LibcCloseReturn owned resources.live (nearCallData (closeArgsData d) ((pc+2)+5)) t →
      runsWith (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) stop post fuel t) :
    runsWith (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) stop post (fuel+3) ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 7) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 7) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  have hArgs : BytesAt d.dmem pc.toBitVec closeArgsBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias argsOffset
      2 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_ofNat',hArgsCode] using h
  have hCall : BytesAt d.dmem (pc+2).toBitVec [0xe8,a,b,c,z] := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+2)
      5 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show Int64.toBitVec 2=BitVec.ofNat 64 2 by rfl,hCallCode] using h
  refine close_prepared_call_loaded (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    owned resources.available resources.live resources.fd fsBase resources.runtime d pc resources.entry stop a b c z
    resources.oldCall fuel post ?_ ?_ ?_ hArgs hCall hTarget ?_ ?_ resources.distinct resources.slot
    resources.ready resources.aligned resources.descriptor resources.contract cont
  · have h := hEngine d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) d pc closeArgsBytes 0 hArgs
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := hEngine (closeArgsData d) 2 (by decide)
    rw [show (Int64.ofNat 2 : Int64)=2 by rfl] at h
    rw [h]
    apply constructor_call fsBase
    simpa [closeArgsData] using hCall 0 (by simp)
  · exact shimCpu_native fsBase isScalar isExternal native _ resources.runtime hEntryExternal hEntryNative
  · intro hEqual
    have h := hScope 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact hStop (hEqual ▸ h)
  · intro hEqual
    have h := hScope 2 (by decide)
    rw [show (Int64.ofNat 2 : Int64)=2 by rfl] at h
    exact hStop (hEqual ▸ h)

/-- Physical native free resources for the emitted cleanup CALL. -/
structure CleanupFreeRuntimeResources (owned : BitVec 64 → Prop) (d : MachineData) (pc stop : Int64) where
  available : MachineData → Prop
  freed : UInt64 → MachineState → Prop
  runtime : MachineState → Effects
  entry : Int64
  oldCall : Int
  distinct : entry ≠ stop
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData (errorFreeArgsData d) ((pc+3)+5))
  aligned : (nearCallData (errorFreeArgsData d) ((pc+3)+5)).regs.rsp.toNat % 16=8
  contract : FreeContract owned available freed entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i

/-- The checked ELF fixes argument preparation and native free dispatch. -/
theorem CleanupFreeRuntimeResources.continue_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (d : MachineData) (pc stop : Int64)
    (resources : CleanupFreeRuntimeResources owned d pc stop) (a b c z : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+argsOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : argsOffset+8 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+argsOffset) 3=errorFreeArgsBytes)
    (hCallCode : image.slice (placement.fileOffset+(argsOffset+3)) 5=[0xe8,a,b,c,z])
    (hTarget : resources.entry=(pc+3)+5+rel32Offset a b c z)
    (hMode : ∀ offset, offset < 8 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hEntryExternal : isExternal resources.entry=false)
    (hEntryNative : native resources.entry=some resources.runtime)
    (fuel : Nat) (post : MachineState → Prop)
    (cont : ∀ t : MachineState, t.pc=(pc+3)+5 →
      ByteReturn owned (nearCallData (errorFreeArgsData d) ((pc+3)+5)) t.data.regs.rax.toUInt8 t → resources.freed d.regs.r13 t →
      runsWith (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) stop post fuel t) :
    runsWith (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) stop post (fuel+3) ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 8) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 8) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  have hArgs : BytesAt d.dmem pc.toBitVec errorFreeArgsBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias argsOffset
      3 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_ofNat',hArgsCode] using h
  have hCall : BytesAt d.dmem (pc+3).toBitVec [0xe8,a,b,c,z] := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+3)
      5 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show Int64.toBitVec 3=BitVec.ofNat 64 3 by rfl,hCallCode] using h
  refine error_free_prepared_call_loaded (optionalCpuEngine (shimCpu fsBase isScalar isExternal native))
    owned resources.available resources.freed fsBase resources.runtime d pc resources.entry stop a b c z
    resources.oldCall fuel post ?_ ?_ ?_ hArgs hCall hTarget ?_ ?_ resources.distinct resources.slot
    resources.ready resources.aligned resources.contract cont
  · have h := hEngine d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) d pc errorFreeArgsBytes 0 hArgs
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := hEngine (errorFreeArgsData d) 3 (by decide)
    rw [show (Int64.ofNat 3 : Int64)=3 by rfl] at h
    rw [h]
    apply constructor_call fsBase
    simpa [errorFreeArgsData] using hCall 0 (by simp)
  · exact shimCpu_native fsBase isScalar isExternal native _ resources.runtime hEntryExternal hEntryNative
  · intro hEqual
    have h := hScope 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact hStop (hEqual ▸ h)
  · intro hEqual
    have h := hScope 3 (by decide)
    rw [show (Int64.ofNat 3 : Int64)=3 by rfl] at h
    exact hStop (hEqual ▸ h)

end Mochi.Machine.Mmap

