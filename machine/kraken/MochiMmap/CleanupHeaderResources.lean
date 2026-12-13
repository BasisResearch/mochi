import MochiMmap.HeaderOffsetCpu
import MochiMmap.CleanupCallResources
import MochiMmap.LocateCloseResources

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

attribute [local irreducible] headerCpu headerOrdinary headerTiny

theorem CleanupCloseRuntimeResources.continue_header_from_elf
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

    (headerBase : Int64) (dispatchOffset : Nat)
    (hHeaderBase : headerBase=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hHeaderCount : dispatchOffset+431 ≤ placement.size)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 7 →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩)
    (fuel : Nat) (post : MachineState → Prop)
    (cont : ∀ t : MachineState, t.pc=(pc+2)+5 →
      LibcCloseReturn owned resources.live (nearCallData (closeArgsData d) ((pc+2)+5)) t →
      runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post fuel t) :
    runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post (fuel+3) ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 7) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 7) :
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    (hWindow e offset hOffset).trans
      (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
        (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset)))
  have hArgs : BytesAt d.dmem pc.toBitVec closeArgsBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias argsOffset
      2 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_ofNat',hArgsCode] using h
  have hCall : BytesAt d.dmem (pc+2).toBitVec [0xe8,a,b,c,z] := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+2)
      5 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show Int64.toBitVec 2=BitVec.ofNat 64 2 by rfl,hCallCode] using h
  refine close_prepared_call_loaded (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native))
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
  · exact (headerCpu_native_preserved image name symtab symbol load placement bias dispatchOffset headerBase
      fsBase isScalar isExternal native hName hSymbol hHeaderBase hHeaderCount hNative
      ⟨nearCallData (closeArgsData d) ((pc+2)+5),resources.entry⟩ (by rw [hEntryNative]; simp)).trans
      (shimCpu_native fsBase isScalar isExternal native ⟨nearCallData (closeArgsData d) ((pc+2)+5),resources.entry⟩ resources.runtime hEntryExternal hEntryNative)
  · intro hEqual
    have h := hScope 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact hStop (hEqual ▸ h)
  · intro hEqual
    have h := hScope 2 (by decide)
    rw [show (Int64.ofNat 2 : Int64)=2 by rfl] at h
    exact hStop (hEqual ▸ h)

theorem CleanupFreeRuntimeResources.continue_header_from_elf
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

    (headerBase : Int64) (dispatchOffset : Nat)
    (hHeaderBase : headerBase=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hHeaderCount : dispatchOffset+431 ≤ placement.size)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 8 →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩)
    (fuel : Nat) (post : MachineState → Prop)
    (cont : ∀ t : MachineState, t.pc=(pc+3)+5 →
      ByteReturn owned (nearCallData (errorFreeArgsData d) ((pc+3)+5)) t.data.regs.rax.toUInt8 t → resources.freed d.regs.r13 t →
      runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post fuel t) :
    runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop post (fuel+3) ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 8) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 8) :
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    (hWindow e offset hOffset).trans
      (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
        (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset)))
  have hArgs : BytesAt d.dmem pc.toBitVec errorFreeArgsBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias argsOffset
      3 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_ofNat',hArgsCode] using h
  have hCall : BytesAt d.dmem (pc+3).toBitVec [0xe8,a,b,c,z] := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+3)
      5 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show Int64.toBitVec 3=BitVec.ofNat 64 3 by rfl,hCallCode] using h
  refine error_free_prepared_call_loaded (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native))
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
  · exact (headerCpu_native_preserved image name symtab symbol load placement bias dispatchOffset headerBase
      fsBase isScalar isExternal native hName hSymbol hHeaderBase hHeaderCount hNative
      ⟨nearCallData (errorFreeArgsData d) ((pc+3)+5),resources.entry⟩ (by rw [hEntryNative]; simp)).trans
      (shimCpu_native fsBase isScalar isExternal native ⟨nearCallData (errorFreeArgsData d) ((pc+3)+5),resources.entry⟩ resources.runtime hEntryExternal hEntryNative)
  · intro hEqual
    have h := hScope 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact hStop (hEqual ▸ h)
  · intro hEqual
    have h := hScope 3 (by decide)
    rw [show (Int64.ofNat 3 : Int64)=3 by rfl] at h
    exact hStop (hEqual ▸ h)

def LocateCloseRuntimeResources.header_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias queryOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (d : MachineData) (pc stop : Int64) (fd number : UInt32)
    (resources : LocateCloseRuntimeResources owned d pc stop fd number)
    (qa qb qc qz ca cb cc cz : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+queryOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : queryOffset+15 ≤ placement.size)
    (hQueryCode : image.slice (placement.fileOffset+queryOffset) 5=[0xe8,qa,qb,qc,qz])
    (hArgsCode : image.slice (placement.fileOffset+(queryOffset+5)) 2=closeArgsBytes)
    (hSaveCode : image.slice (placement.fileOffset+(queryOffset+7)) 3=savedErrnoBytes)
    (hCloseCode : image.slice (placement.fileOffset+(queryOffset+10)) 5=[0xe8,ca,cb,cc,cz])
    (hQueryTarget : resources.queryEntry=pc+5+rel32Offset qa qb qc qz)
    (hCloseTarget : resources.closeEntry=(((pc+5)+2)+3)+5+rel32Offset ca cb cc cz)
    (hMode : ∀ offset, offset < 15 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hQueryExternal : isExternal resources.queryEntry=false)
    (hQueryNative : native resources.queryEntry=some resources.queryRuntime)
    (hCloseExternal : isExternal resources.closeEntry=false)
    (hCloseNative : native resources.closeEntry=some resources.closeRuntime)
    (headerBase : Int64) (dispatchOffset : Nat)
    (hHeaderBase : headerBase=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hHeaderCount : dispatchOffset+431 ≤ placement.size)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < 15 →
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩) :
    LocateCloseInputs (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) owned fsBase d pc stop fd number := by
  have hScope (offset : Nat) (hOffset : offset < 15) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (queryOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 15) :
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    (hWindow e offset hOffset).trans
      (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
        (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset)))
  have hDistinct (offset : Nat) (hOffset : offset < 15) : pc+.ofNat offset ≠ stop := by
    intro hEqual
    exact hStop (hEqual ▸ hScope offset hOffset)
  have hQuery := Elf.symbol_fragment_loaded image name symtab symbol load placement bias queryOffset
    5 d.dmem hSymbol hText (by omega)
  have hArgs := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (queryOffset+5)
    2 d.dmem hSymbol hText (by omega)
  have hSave := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (queryOffset+7)
    3 d.dmem hSymbol hText (by omega)
  have hClose := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (queryOffset+10)
    5 d.dmem hSymbol hText (by omega)
  have hQueryBytes : BytesAt d.dmem pc.toBitVec [0xe8,qa,qb,qc,qz] := by
    simpa only [hBase,Int64.toBitVec_ofNat',hQueryCode] using hQuery
  refine {
    queryOwned := resources.queryOwned
    live := resources.live
    closeAvailable := resources.closeAvailable
    errnoAddress := resources.errnoAddress
    queryRuntime := resources.queryRuntime
    closeRuntime := resources.closeRuntime
    queryEntry := resources.queryEntry
    closeEntry := resources.closeEntry
    qa := qa
    qb := qb
    qc := qc
    qz := qz
    ca := ca
    cb := cb
    cc := cc
    cz := cz
    oldCall := resources.oldCall
    hqueryCode := ?_
    hqueryRuntime := ?_
    hargsCode := ?_
    hsaveCode := ?_
    hcloseCode := ?_
    hcloseRuntime := ?_
    hcQuery := hQueryBytes
    hcArgs := ?_
    hcSave := ?_
    hcClose := ?_
    hArgsOwned := resources.hArgsOwned
    hSaveOwned := resources.hSaveOwned
    hCloseOwned := resources.hCloseOwned
    hErrnoOwned := resources.hErrnoOwned
    hInclude := resources.hInclude
    hSeparate := resources.hSeparate
    htQuery := hQueryTarget
    htClose := hCloseTarget
    hsQuery := ?_
    hsQueryEntry := resources.hsQueryEntry
    hsArgs := ?_
    hsSave := ?_
    hsClose := ?_
    hsCloseEntry := resources.hsCloseEntry
    hslot := resources.hslot
    havailable := resources.havailable
    halign := resources.halign
    herrno := resources.herrno
    hfd := resources.hfd
    hqueryContract := resources.hqueryContract
    hcloseContract := resources.hcloseContract
    hLiveSlot := resources.hLiveSlot
    hCloseAvailable := resources.hCloseAvailable
  }
  · have h := hEngine d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    rw [h]
    apply constructor_call fsBase
    simpa using hQueryBytes 0 (by simp)
  · exact (headerCpu_native_preserved image name symtab symbol load placement bias dispatchOffset headerBase
      fsBase isScalar isExternal native hName hSymbol hHeaderBase hHeaderCount hNative
      ⟨nearCallData d (pc+5),resources.queryEntry⟩ (by rw [hQueryNative]; simp)).trans
      (shimCpu_native fsBase isScalar isExternal native ⟨nearCallData d (pc+5),resources.queryEntry⟩ resources.queryRuntime hQueryExternal hQueryNative)
  · intro e hBytes
    have h := hEngine e 5 (by decide)
    rw [show (Int64.ofNat 5 : Int64)=5 by rfl] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) e (pc+5) closeArgsBytes 0 hBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e hBytes
    have h : optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,(pc+5)+2⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,(pc+5)+2⟩ := by
      simpa only [Int64.add_assoc,show (5+2 : Int64)=Int64.ofNat 7 by decide] using hEngine e 7 (by decide)
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) e ((pc+5)+2) savedErrnoBytes 0 hBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e hBytes
    have h : optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,((pc+5)+2)+3⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,((pc+5)+2)+3⟩ := by
      simpa only [Int64.add_assoc,show (5+(2+3) : Int64)=Int64.ofNat 10 by decide] using hEngine e 10 (by decide)
    rw [h]
    apply constructor_call fsBase
    simpa using hBytes 0 (by simp)
  · intro e
    exact (headerCpu_native_preserved image name symtab symbol load placement bias dispatchOffset headerBase
      fsBase isScalar isExternal native hName hSymbol hHeaderBase hHeaderCount hNative
      ⟨e,resources.closeEntry⟩ (by rw [hCloseNative]; simp)).trans
      (shimCpu_native fsBase isScalar isExternal native ⟨e,resources.closeEntry⟩ resources.closeRuntime hCloseExternal hCloseNative)
  · simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show (Int64.toBitVec 5)=5#64 by rfl,hArgsCode] using hArgs
  · simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show (Int64.toBitVec 5)=5#64 by rfl,show (Int64.toBitVec 2)=2#64 by rfl,
      show (5#64+2#64)=BitVec.ofNat 64 7 by decide,hSaveCode] using hSave
  · simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show (Int64.toBitVec 5)=5#64 by rfl,show (Int64.toBitVec 2)=2#64 by rfl,
      show (Int64.toBitVec 3)=3#64 by rfl,show (5#64+(2#64+3#64))=BitVec.ofNat 64 10 by decide,
      hCloseCode] using hClose
  · simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hDistinct 0 (by decide)
  · simpa only [show (Int64.ofNat 5 : Int64)=5 by rfl] using hDistinct 5 (by decide)
  · simpa only [Int64.add_assoc,show (5+2 : Int64)=Int64.ofNat 7 by decide] using hDistinct 7 (by decide)
  · simpa only [Int64.add_assoc,show (5+(2+3) : Int64)=Int64.ofNat 10 by decide] using hDistinct 10 (by decide)
end Mochi.Machine.Mmap

