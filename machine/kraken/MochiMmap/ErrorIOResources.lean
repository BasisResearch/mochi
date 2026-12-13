import MochiMmap.IOResources
import MochiMmap.ErrorIOInputs

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- The emitted error-allocation guard retains its scalar effects. -/
theorem error_guard_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec errorAllocGuardBytes) (hOffset : offset ∈ [0,3]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl
  · apply constructor_scalar_at lookup d base errorAllocGuardBytes 0 hBytes <;> simp [errorAllocGuardBytes]
  · apply constructor_scalar_0f lookup ⟨d,base+.ofNat 3⟩ 0x84
    · simpa [errorAllocGuardBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat'] using hBytes 3 (by simp [errorAllocGuardBytes])
    · have hByte := hBytes 4 (by simp [errorAllocGuardBytes])
      simpa [errorAllocGuardBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.add_assoc,
        show (BitVec.ofNat 64 3)+1#64=BitVec.ofNat 64 4 by decide] using hByte
    · decide

/-- Physical native allocation and caller/TLS resources for the represented error return. -/
structure ErrorHeartbeatRuntimeResources (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (d caller : MachineData) (stop heartbeatPC pc : Int64) where
  available : MachineData → Prop
  runtime : MachineState → Effects
  entry : Int64
  oldCallSlot : Int
  canary : Int
  hGuardOwned : ∀ i, i < errorAllocGuardBytes.length → owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i)
  hWordsOwned : ∀ i, i < 17 → owned ((pc+19).toBitVec+BitVec.ofNat 64 i)
  hEpilogueOwned : ∀ i, i < 37 → owned (((pc+19)+17).toBitVec+BitVec.ofNat 64 i)
  hStackOwned : ∀ i, i < 40 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i)
  hTlsOwned : ∀ i, i < 8 → owned (fsBase+40#64+BitVec.ofNat 64 i)
  hCanaryOwned : ∀ i, i < 8 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i)
  hStackSeparate : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j
  hsEntry : entry ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot
  halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8
  hcontract : AllocAbiContract owned available entry runtime
  hStack : OpenReturnStack large d caller stop
  hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary
  hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary
  heartbeatEntry : Int64
  live : MachineData → Prop
  heartbeatAvailable : MachineData → Prop
  heartbeatRuntime : MachineState → Effects
  hsHeartbeatEntry : heartbeatEntry ≠ stop
  hHeartbeatAvailable : heartbeatAvailable (nearCallData d (heartbeatPC+5))
  hHeartbeatContract : HeartbeatContract owned live heartbeatAvailable heartbeatEntry heartbeatRuntime
  hArgsOwned : ∀ i, i < 5 → owned (pc.toBitVec+BitVec.ofNat 64 i)
  hCallOwned : ∀ i, i < 5 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i)
  hLiveSlot : ∀ e, OpenLoopFrame owned d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word
  hAllocAvailable : ∀ e, OpenLoopFrame owned d e → live e →
      available (nearCallData (objectAllocArgsData false e) (pc+5+5))

/-- Every instruction in the complete error IO return is fetched from the whole ELF. -/
def ErrorHeartbeatRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (stop heartbeatPC pc : Int64)
    (resources : ErrorHeartbeatRuntimeResources owned large fsBase d caller stop heartbeatPC pc)
    (a b c z ha hb hc hz : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+argsOffset))
    (hHeartbeatBase : heartbeatPC=Int64.ofNat (bias+placement.virtualAddress+(argsOffset-5)))
    (hBefore : 5 ≤ argsOffset)
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : argsOffset+73 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+(argsOffset+0)) 5=objectAllocArgsBytes false)
    (hCallCode : image.slice (placement.fileOffset+(argsOffset+5)) 5=[0xe8,a,b,c,z])
    (hGuardCode : image.slice (placement.fileOffset+(argsOffset+10)) 9=errorAllocGuardBytes)
    (hWordsCode : image.slice (placement.fileOffset+(argsOffset+19)) 17=ioResultWordsBytes true)
    (hEpilogueCode : image.slice (placement.fileOffset+(argsOffset+36)) 37=openEpilogueBytes large)
    (hHeartbeatCode : image.slice (placement.fileOffset+(argsOffset-5)) 5=[0xe8,ha,hb,hc,hz])
    (hTarget : resources.entry=pc+5+5+rel32Offset a b c z)
    (hHeartbeatTarget : resources.heartbeatEntry=heartbeatPC+5+rel32Offset ha hb hc hz)
    (hMode : ∀ offset, offset < 73 → isScalar (pc+.ofNat offset)=false)
    (hHeartbeatMode : isScalar heartbeatPC=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hStop : ¬Elf.ShimAddress image bias stop)
    (hEntryExternal : isExternal resources.entry=false)
    (hEntryNative : native resources.entry=some resources.runtime)
    (hHeartbeatExternal : isExternal resources.heartbeatEntry=false)
    (hHeartbeatNative : native resources.heartbeatEntry=some resources.heartbeatRuntime) :
    ErrorHeartbeatInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) owned large fsBase d caller stop heartbeatPC := by
  have hScope (offset : Nat) (hOffset : offset < 73) :
      Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hHeartbeatScope : Elf.ShimAddress image bias heartbeatPC := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset-5) (by omega)
    simpa only [hHeartbeatBase] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 73) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  have hAt (e : MachineData) (point : Int64) (offset : Nat) (hPoint : point=pc+.ofNat offset)
      (hOffset : offset < 73) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,point⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,point⟩ := by
    rw [hPoint]
    exact hEngine e offset hOffset
  have hOutside (point : Int64) (offset : Nat) (hPoint : point=pc+.ofNat offset)
      (hOffset : offset < 73) : point ≠ stop := by
    intro hEqual
    exact hStop (hEqual ▸ hPoint.symm ▸ hScope offset hOffset)
  have hEpilogue : (pc+19)+17=pc+.ofNat 36 := by
    simp only [Int64.add_assoc,show (19+17 : Int64)=Int64.ofNat 36 by decide]
  have hWindow (offset length : Nat) (bytes : List UInt8)
      (hWindowCount : argsOffset+offset+length ≤ placement.size)
      (hWindowCode : image.slice (placement.fileOffset+(argsOffset+offset)) length=bytes) :
      BytesAt d.dmem (pc+.ofNat offset).toBitVec bytes := by
    have h := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+offset)
      length d.dmem hSymbol hText hWindowCount
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,hWindowCode] using h
  have hHeartbeatLoaded := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset-5)
    5 d.dmem hSymbol hText (by omega)
  have hHeartbeatBytes : BytesAt d.dmem heartbeatPC.toBitVec [0xe8,ha,hb,hc,hz] := by
    simpa only [hHeartbeatBase,Int64.toBitVec_ofNat',hHeartbeatCode] using hHeartbeatLoaded
  refine {
    available := resources.available
    runtime := resources.runtime
    pc := pc
    entry := resources.entry
    a := a
    b := b
    c := c
    z := z
    oldCallSlot := resources.oldCallSlot
    canary := resources.canary
    hargs := ?_
    hcall := ?_
    hruntime := ?_
    hguard := ?_
    hwords := ?_
    hload := ?_
    hcheck := ?_
    hreturn := ?_
    hcArgs := ?_
    hcCall := ?_
    hcGuard := ?_
    hcWords := ?_
    hcEpilogue := ?_
    hGuardOwned := resources.hGuardOwned
    hWordsOwned := resources.hWordsOwned
    hEpilogueOwned := resources.hEpilogueOwned
    hStackOwned := resources.hStackOwned
    hTlsOwned := resources.hTlsOwned
    hCanaryOwned := resources.hCanaryOwned
    hStackSeparate := resources.hStackSeparate
    ht := hTarget
    hsArgs := ?_
    hsCall := ?_
    hsEntry := resources.hsEntry
    hsGuard := ?_
    hsWords := ?_
    hsEpilogue := ?_
    hslot := resources.hslot
    halign := resources.halign
    hcontract := resources.hcontract
    hStack := resources.hStack
    hTls := resources.hTls
    hCanary := resources.hCanary
    heartbeatEntry := resources.heartbeatEntry
    ha := ha
    hb := hb
    hc := hc
    hz := hz
    live := resources.live
    heartbeatAvailable := resources.heartbeatAvailable
    heartbeatRuntime := resources.heartbeatRuntime
    hPC := ?_
    hHeartbeatCode := ?_
    hHeartbeatRuntime := ?_
    hcHeartbeat := hHeartbeatBytes
    htHeartbeat := hHeartbeatTarget
    hsHeartbeat := ?_
    hsHeartbeatEntry := resources.hsHeartbeatEntry
    hHeartbeatAvailable := resources.hHeartbeatAvailable
    hHeartbeatContract := resources.hHeartbeatContract
    hArgsOwned := resources.hArgsOwned
    hCallOwned := resources.hCallOwned
    hLiveSlot := resources.hLiveSlot
    hAllocAvailable := resources.hAllocAvailable
  }

  · intro e hBytes
    rw [hAt e pc 0 (by simp) (by omega)]
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      object_args_constructor_engine (fetchG fsBase) false e pc 0 hBytes (by decide)
  · intro e hBytes
    rw [hAt e (pc+5) 5 (by rfl) (by omega)]
    apply constructor_call fsBase
    simpa using hBytes 0 (by simp)
  · intro e
    exact shimCpu_native fsBase isScalar isExternal native _ resources.runtime hEntryExternal hEntryNative
  · intro e offset hOffset hBytes
    rw [hAt e ((pc+5+5)+.ofNat offset) (10+offset)
      (by simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide])
      (by simp at hOffset; omega)]
    exact error_guard_constructor_engine (fetchG fsBase) e (pc+5+5) offset hBytes hOffset
  · intro e offset hOffset hBytes
    rw [hAt e ((pc+19)+.ofNat offset) (19+offset)
      (by simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 19 : Int64)=19 by rfl])
      (by simp at hOffset; omega)]
    exact io_words_constructor_engine (fetchG fsBase) true e (pc+19) offset hBytes hOffset
  · intro e hBytes
    rw [hAt e _ 36 hEpilogue (by omega)]
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      open_load_constructor_engine (fetchG fsBase) large e (((pc+19)+17)) 0 hBytes (by decide)
  · intro e offset hOffset hBytes
    rw [hAt e (((((pc+19)+17))+8)+.ofNat offset) (36+8+offset)
      (by simp only [hEpilogue,Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 8 : Int64)=8 by rfl])
      (by simp at hOffset; omega)]
    exact canary_check_constructor_engine (fetchG fsBase) e ((((pc+19)+17))+8) offset hBytes hOffset
  · intro e offset hOffset hBytes
    rw [hAt e (((((pc+19)+17))+23)+.ofNat offset) (36+23+offset)
      (by simp only [hEpilogue,Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 23 : Int64)=23 by rfl])
      (by simp at hOffset; omega)]
    exact open_return_constructor_engine (fetchG fsBase) large e ((((pc+19)+17))+23) offset hBytes hOffset
  · simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hWindow 0 5 _ (by omega) hArgsCode
  · exact hWindow 5 5 _ (by omega) hCallCode
  · simpa only [Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide] using hWindow 10 9 _ (by omega) hGuardCode
  · exact hWindow 19 17 _ (by omega) hWordsCode
  · rw [hEpilogue]
    exact hWindow _ 37 _ hCount hEpilogueCode
  · exact hOutside pc 0 (by simp) (by omega)
  · exact hOutside (pc+5) 5 (by rfl) (by omega)
  · intro offset hOffset
    exact hOutside ((pc+5+5)+.ofNat offset) (10+offset)
      (by simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide])
      (by simp at hOffset; omega)
  · intro offset hOffset
    exact hOutside ((pc+19)+.ofNat offset) (19+offset)
      (by simp only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 19 : Int64)=19 by rfl])
      (by simp at hOffset; omega)
  · intro offset hOffset
    exact hOutside ((((pc+19)+17))+.ofNat offset) (36+offset)
      (by simp only [hEpilogue,Int64.ofNat_add,Int64.add_assoc]) (by omega)
  · rw [hBase,hHeartbeatBase]
    simp only [show (5 : Int64)=Int64.ofNat 5 by rfl,←Int64.ofNat_add]
    congr 1
    omega
  · rw [shimCpu_mixed fsBase isScalar isExternal native _ hHeartbeatMode
      (hExternal _ hHeartbeatScope) (hNative _ hHeartbeatScope)]
    apply constructor_call fsBase
    simpa using hHeartbeatBytes 0 (by simp)
  · exact shimCpu_native fsBase isScalar isExternal native _ resources.heartbeatRuntime hHeartbeatExternal hHeartbeatNative
  · intro hEqual
    exact hStop (hEqual ▸ hHeartbeatScope)

end Mochi.Machine.Mmap

