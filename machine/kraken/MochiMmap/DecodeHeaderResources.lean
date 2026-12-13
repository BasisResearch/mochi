import MochiMmap.ErrorHeaderResources
import MochiMmap.DecodeErrorResources

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

attribute [local irreducible] headerCpu headerOrdinary headerTiny

/-- Decoding and publishing an error retains the original represented return in the composed CPU. -/
theorem DecodeErrorRuntimeResources.complete_header_from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias callOffset : Nat) (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (resources : DecodeErrorRuntimeResources owned false fsBase d caller pc stop rep number path)
    (a b c z ia ib ic iz ha hb hc hz : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+callOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hTextOwned : ∀ i, i < placement.textSize → owned (BitVec.ofNat 64 (bias+placement.textAddress+i)))
    (hCount : callOffset+86 ≤ placement.size)
    (hCallCode : image.slice (placement.fileOffset+callOffset) 5=[0xe8,a,b,c,z])
    (hMoveCode : image.slice (placement.fileOffset+(callOffset+5)) 3=errorObjectMoveBytes)
    (hHeartbeatCode : image.slice (placement.fileOffset+(callOffset+8)) 5=[0xe8,ha,hb,hc,hz])
    (hArgsCode : image.slice (placement.fileOffset+(callOffset+13)) 5=objectAllocArgsBytes false)
    (hIOCallCode : image.slice (placement.fileOffset+(callOffset+18)) 5=[0xe8,ia,ib,ic,iz])
    (hGuardCode : image.slice (placement.fileOffset+(callOffset+23)) 9=errorAllocGuardBytes)
    (hWordsCode : image.slice (placement.fileOffset+(callOffset+32)) 17=ioResultWordsBytes true)
    (hEpilogueCode : image.slice (placement.fileOffset+(callOffset+49)) 37=openEpilogueBytes false)
    (hTarget : resources.entry=pc+5+rel32Offset a b c z)
    (hIOTarget : ∀ e frame represented live,
      (resources.contexts e frame represented live).tail.entry=(pc+13)+5+5+rel32Offset ia ib ic iz)
    (hHeartbeatTarget : ∀ e frame represented live,
      (resources.contexts e frame represented live).tail.heartbeatEntry=(pc+8)+5+rel32Offset ha hb hc hz)
    (hMode : ∀ offset, offset < 86 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hEntryExternal : isExternal resources.entry=false)
    (hEntryNative : native resources.entry=some resources.runtime)
    (hIOExternal : ∀ e frame represented live,
      isExternal (resources.contexts e frame represented live).tail.entry=false)
    (hIONative : ∀ e frame represented live,
      native (resources.contexts e frame represented live).tail.entry=some (resources.contexts e frame represented live).tail.runtime)
    (hHeartbeatExternal : ∀ e frame represented live,
      isExternal (resources.contexts e frame represented live).tail.heartbeatEntry=false)
    (hHeartbeatNative : ∀ e frame represented live,
      native (resources.contexts e frame represented live).tail.heartbeatEntry=some (resources.contexts e frame represented live).tail.heartbeatRuntime)
    (headerBase : Int64) (dispatchOffset : Nat)
    (hHeaderBase : headerBase=Int64.ofNat (bias+placement.virtualAddress+dispatchOffset))
    (hHeaderCount : dispatchOffset+431 ≤ placement.size)
    (hDecoderClose : pc=headerCopyClose false headerBase+141) :
    runsWith (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value number path) 22 ⟨d,pc⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 86) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (callOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 86) :
      optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ := by
    have preserved := headerCpu_close fsBase isScalar isExternal native headerBase e (141+offset) (by omega)
    have point : headerCopyClose false headerBase+.ofNat (141+offset)=pc+.ofNat offset := by
      simp only [hDecoderClose,Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 141 : Int64)=141 by rfl]
    rw [point] at preserved
    exact preserved.trans (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset)))
  have hCall : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z] := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias callOffset
      5 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_ofNat',hCallCode] using h
  have hMove : BytesAt d.dmem (pc+5).toBitVec errorObjectMoveBytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (callOffset+5)
      3 d.dmem hSymbol hText (by omega)
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show Int64.toBitVec 5=5#64 by rfl,hMoveCode] using h
  refine decode_error_call_published_loaded
    (optionalCpuEngine (headerCpu fsBase (headerOrdinary false headerBase) (headerTiny false headerBase) isScalar isExternal native)) owned resources.available resources.live
    rep number path fsBase resources.runtime d pc resources.entry stop a b c z resources.oldCall 19 _
    ?_ ?_ ?_ hCall hMove resources.hMoveOwned resources.hSeparate hTarget ?_ resources.hsEntry ?_
    resources.hslot resources.havailable resources.halign resources.hnumber resources.hpath
    resources.hcontract resources.hLiveFrame ?_
  · have h := hEngine d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    apply h.trans
    apply constructor_call fsBase
    simpa using hCall 0 (by simp)
  · have preserved := headerCpu_native_preserved image name symtab symbol load placement bias dispatchOffset headerBase
      fsBase isScalar isExternal native hName hSymbol hHeaderBase hHeaderCount hNative
      ⟨nearCallData d (pc+5),resources.entry⟩ (by rw [hEntryNative]; simp)
    exact preserved.trans (shimCpu_native fsBase isScalar isExternal native
      ⟨nearCallData d (pc+5),resources.entry⟩ resources.runtime hEntryExternal hEntryNative)
  · intro e hBytes
    have h := hEngine e 5 (by decide)
    rw [show (Int64.ofNat 5 : Int64)=5 by rfl] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) e (pc+5) errorObjectMoveBytes 0 hBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hEqual
    have h := hScope 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    exact hStop (hEqual ▸ h)
  · intro hEqual
    have h := hScope 5 (by decide)
    rw [show (Int64.ofNat 5 : Int64)=5 by rfl] at h
    exact hStop (hEqual ▸ h)
  · intro e frame represented live
    let tail := resources.contexts e frame represented live
    have hCurrentText := Elf.TextLoaded.frame image placement.textOffset placement.textAddress placement.textSize bias
      owned d.dmem e.dmem hText hTextOwned frame.memory
    have hArgsBase : pc+13=Int64.ofNat (bias+placement.virtualAddress+(callOffset+13)) := by
      simp only [hBase,Int64.ofNat_add,Int64.add_assoc]
      rfl
    have hHeartbeatBase : pc+8=Int64.ofNat (bias+placement.virtualAddress+((callOffset+13)-5)) := by
      rw [show (callOffset+13)-5=callOffset+8 by omega]
      simp only [hBase,Int64.ofNat_add,Int64.add_assoc]
      rfl
    have hRun := tail.complete_header_from_elf image name symtab symbol load placement bias (callOffset+13)
      isScalar isExternal native owned fsBase e caller stop (pc+8) (pc+13) rep number path
      ia ib ic iz ha hb hc hz hName hSymbol hArgsBase hHeartbeatBase (by omega) hCurrentText (by omega)
      (by simpa only [Nat.add_assoc] using hArgsCode)
      (by simpa only [Nat.add_assoc] using hIOCallCode)
      (by simpa only [Nat.add_assoc] using hGuardCode)
      (by simpa only [Nat.add_assoc] using hWordsCode)
      (by simpa only [Nat.add_assoc] using hEpilogueCode)
      (by simpa only [show (callOffset+13)-5=callOffset+8 by omega] using hHeartbeatCode)
      (hIOTarget e frame represented live) (hHeartbeatTarget e frame represented live)
      (by
        intro offset hOffset
        simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 13 : Int64)=13 by rfl] using
          hMode (13+offset) (by omega))
      (by simpa only [show (Int64.ofNat 8 : Int64)=8 by rfl] using hMode 8 (by decide))
      hExternal hNative hStop (hIOExternal e frame represented live) (hIONative e frame represented live)
      (hHeartbeatExternal e frame represented live) (hHeartbeatNative e frame represented live)
      headerBase dispatchOffset hHeaderBase hHeaderCount
      (by simp only [hDecoderClose,Int64.add_assoc]; rfl)
      (by simp only [hDecoderClose,Int64.add_assoc]; rfl)
    apply runsWith_post_mono ?_ hRun
    intro final hFinal
    exact ⟨e.regs.rbx,hFinal.1.memory_frame frame.memory,hFinal.2⟩

end Mochi.Machine.Mmap

