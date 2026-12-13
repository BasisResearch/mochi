import MochiMmap.ShimCpu
import MochiMmap.OpenEngine
import MochiMmap.ElfFragment

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical Linux open/errno resources and invariants without C-code assumptions. -/
structure OpenRetryRuntimeResources where
  owned : BitVec 64 → Prop
  queryOwned : BitVec 64 → Prop
  errnoAddress : UInt64
  available : MachineData → LinuxOpenReply → Prop
  runtime : LinuxOpenReply → MachineState → Effects
  queryRuntime : MachineState → Effects
  live : MachineData → Prop
  large : Bool
  fsBase : BitVec 64
  initial : MachineData
  stream : LinuxOpenStream
  pc : Int64
  callPC : Int64
  entry : Int64
  queryEntry : Int64
  codeOwned : ∀ i, i < (if large then 44 else 43) → owned (pc.toBitVec+BitVec.ofNat 64 i)
  cString : large=false → initial.regs.r12.toBitVec=initial.regs.rbp.toBitVec+32#64
  callSeparate : ∀ p, owned p → ∀ i, i < 8 →
    p ≠ initial.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  callAlign : (nearCallData initial (callPC+5)).regs.rsp.toNat % 16=8
  queryInclude : ∀ p, owned p → queryOwned p
  pathTagOwned : owned (initial.regs.rbp.toBitVec+7#64)
  pathTag : Mem.loadInt initial.dmem (initial.regs.rbp.toBitVec+7#64) 1=some 249
  errnoOwned : ∀ i, i < 4 → queryOwned (errnoAddress.toBitVec+BitVec.ofNat 64 i)
  querySeparate : ∀ p, queryOwned p → ∀ i, i < 8 →
    p ≠ initial.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  contract : LibcOpenContract owned errnoAddress available entry runtime
  queryContract : ErrnoLocationContract queryOwned live errnoAddress queryEntry queryRuntime
  availableAt : ∀ k e af, OpenLoopFrame owned initial e → live e →
    available (nearCallData (openArgsData e af) (callPC+5)) (stream.skip k).current
  liveAt : ∀ k e af, OpenLoopFrame owned initial e → live e →
    (runtime (stream.skip k).current ⟨nearCallData (openArgsData e af) (callPC+5),entry⟩).All
      (fun t => live t.data)
  liveFrame : ∀ before after : MachineData, after.dmem=before.dmem →
    after.regs.rsp=before.regs.rsp → live before → live after
  liveSlot : ∀ e, OpenLoopFrame owned initial e → live e →
    ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word
  liveCall : ∀ e returnPC, live e → live (nearCallData e returnPC)

/-- The fixed fetched CPU and exact Linux external dispatcher instantiate the original retry context. -/
def OpenRetryRuntimeResources.context
    (image : Elf.Input) (bias : Nat) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (resources : OpenRetryRuntimeResources)
    (a b c z qa qb qc qz ea eb ec ez : UInt8)
    (hCallPC : resources.callPC=resources.pc+.ofNat (if resources.large then 11 else 10))
    (hCode : BytesAt resources.initial.dmem resources.pc.toBitVec
      (openLoopBytes resources.large a b c z qa qb qc qz ea eb ec ez))
    (hCallTarget : resources.entry=resources.callPC+5+rel32Offset a b c z)
    (hQueryTarget : resources.queryEntry=(resources.callPC+11)+5+rel32Offset qa qb qc qz)
    (hScope : ∀ offset, offset < (if resources.large then 44 else 43) →
      Elf.ShimAddress image bias (resources.pc+.ofNat offset))
    (hMode : ∀ offset, offset < (if resources.large then 44 else 43) →
      isScalar (resources.pc+.ofNat offset)=false)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    (hOpenExternal : isExternal resources.entry=true)
    (hQueryExternal : isExternal resources.queryEntry=false)
    (hQueryNative : native resources.queryEntry=some resources.queryRuntime) : OpenRetryContext := by
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < (if resources.large then 44 else 43)) :
      optionalCpuEngine (shimCpu resources.fsBase isScalar isExternal native) ⟨e,resources.pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG resources.fsBase) ⟨e,resources.pc+.ofNat offset⟩ :=
    shimCpu_mixed resources.fsBase isScalar isExternal native _
      (hMode offset hOffset) (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  have hBound : 0 < (if resources.large then 44 else 43) := by cases resources.large <;> decide
  refine {
    cpuStep := shimCpu resources.fsBase isScalar isExternal native
    external := libcOpenExternal resources.runtime
    owned := resources.owned
    queryOwned := resources.queryOwned
    errnoAddress := resources.errnoAddress
    available := resources.available
    runtime := resources.runtime
    queryRuntime := resources.queryRuntime
    live := resources.live
    large := resources.large
    fsBase := resources.fsBase
    initial := resources.initial
    stream := resources.stream
    pc := resources.pc
    callPC := resources.callPC
    entry := resources.entry
    queryEntry := resources.queryEntry
    codeOwned := resources.codeOwned
    cString := resources.cString
    callSeparate := resources.callSeparate
    callAlign := resources.callAlign
    queryInclude := resources.queryInclude
    pathTagOwned := resources.pathTagOwned
    pathTag := resources.pathTag
    errnoOwned := resources.errnoOwned
    querySeparate := resources.querySeparate
    contract := resources.contract
    queryContract := resources.queryContract
    availableAt := resources.availableAt
    liveAt := resources.liveAt
    liveFrame := resources.liveFrame
    liveSlot := resources.liveSlot
    liveCall := resources.liveCall
    a := a
    b := b
    c := c
    z := z
    qa := qa
    qb := qb
    qc := qc
    qz := qz
    ea := ea
    eb := eb
    ec := ec
    ez := ez
    callPC_eq := hCallPC
    code := hCode
    callTarget := hCallTarget
    queryTarget := hQueryTarget
    callDistinct := ?_
    queryDistinct := ?_
    argsCode := ?_
    callCode := ?_
    resultCode := ?_
    queryCode := ?_
    queryRuntimeCode := ?_
    decisionCode := ?_
    tagCode := ?_
    entryAbsent := ?_
    externalOpen := ?_
  }
  · intro hEqual
    have hCallScope : Elf.ShimAddress image bias resources.callPC := by
      rw [hCallPC]
      exact hScope _ (by cases resources.large <;> decide)
    have hAbsent := hExternal _ hCallScope
    rw [hEqual,hOpenExternal] at hAbsent
    contradiction
  · intro hEqual
    have hCode := hNative _ (hScope 0 hBound)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl, Int64.add_zero] at hCode
    rw [←hEqual,hQueryNative] at hCode
    contradiction
  · intro e offset hOffset hBytes
    rw [hEngine e offset (by cases h : resources.large <;> simp [h] at hOffset ⊢ <;> omega)]
    exact open_args_constructor_engine (fetchG resources.fsBase) resources.large e resources.pc offset hBytes hOffset
  · intro e hBytes
    have hPoint : optionalCpuEngine (shimCpu resources.fsBase isScalar isExternal native) ⟨e,resources.callPC⟩=
        stepConstructorVectorUsing (fetchG resources.fsBase) ⟨e,resources.callPC⟩ := by
      rw [hCallPC]
      exact hEngine e _ (by cases resources.large <;> decide)
    rw [hPoint]
    apply constructor_call resources.fsBase
    simpa using hBytes 0 (by simp)
  · intro e offset hOffset hBytes
    have hPosition : (resources.callPC+5)+.ofNat offset=
        resources.pc+.ofNat ((if resources.large then 11 else 10)+5+offset) := by
      simp only [hCallPC, Int64.ofNat_add, Int64.add_assoc, show (Int64.ofNat 5 : Int64)=5 by rfl]
    have hPoint : optionalCpuEngine (shimCpu resources.fsBase isScalar isExternal native)
        ⟨e,(resources.callPC+5)+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG resources.fsBase) ⟨e,(resources.callPC+5)+.ofNat offset⟩ := by
      rw [hPosition]
      exact hEngine e _ (by cases resources.large <;> simp at hOffset ⊢ <;> omega)
    rw [hPoint]
    exact open_result_constructor_engine (fetchG resources.fsBase) resources.large e (resources.callPC+5) offset hBytes hOffset
  · intro e hBytes
    have hPosition : resources.callPC+11=
        resources.pc+.ofNat ((if resources.large then 11 else 10)+11) := by
      simp only [hCallPC, Int64.ofNat_add, Int64.add_assoc, show (Int64.ofNat 11 : Int64)=11 by rfl]
    have hPoint : optionalCpuEngine (shimCpu resources.fsBase isScalar isExternal native) ⟨e,resources.callPC+11⟩=
        stepConstructorVectorUsing (fetchG resources.fsBase) ⟨e,resources.callPC+11⟩ := by
      rw [hPosition]
      exact hEngine e _ (by cases resources.large <;> decide)
    rw [hPoint]
    apply constructor_call resources.fsBase
    simpa using hBytes 0 (by simp)
  · intro e
    exact shimCpu_native resources.fsBase isScalar isExternal native ⟨e,resources.queryEntry⟩
      resources.queryRuntime hQueryExternal hQueryNative
  · intro e offset hOffset hBytes
    have hPosition : ((resources.callPC+11)+5)+.ofNat offset=
        resources.pc+.ofNat ((if resources.large then 11 else 10)+11+5+offset) := by
      simp only [hCallPC, Int64.ofNat_add, Int64.add_assoc,
        show (Int64.ofNat 11 : Int64)=11 by rfl, show (Int64.ofNat 5 : Int64)=5 by rfl]
    have hPoint : optionalCpuEngine (shimCpu resources.fsBase isScalar isExternal native)
        ⟨e,((resources.callPC+11)+5)+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG resources.fsBase) ⟨e,((resources.callPC+11)+5)+.ofNat offset⟩ := by
      rw [hPosition]
      exact hEngine e _ (by cases resources.large <;> simp at hOffset ⊢ <;> omega)
    rw [hPoint]
    exact open_errno_constructor_engine (fetchG resources.fsBase) e ((resources.callPC+11)+5)
      ea eb ec ez offset hBytes hOffset
  · intro e offset hOffset hBytes
    have hPosition : ((resources.callPC+11)+16)+.ofNat offset=
        resources.pc+.ofNat ((if resources.large then 11 else 10)+11+16+offset) := by
      simp only [hCallPC, Int64.ofNat_add, Int64.add_assoc,
        show (Int64.ofNat 11 : Int64)=11 by rfl, show (Int64.ofNat 16 : Int64)=16 by rfl]
    have hPoint : optionalCpuEngine (shimCpu resources.fsBase isScalar isExternal native)
        ⟨e,((resources.callPC+11)+16)+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG resources.fsBase) ⟨e,((resources.callPC+11)+16)+.ofNat offset⟩ := by
      rw [hPosition]
      exact hEngine e _ (by cases resources.large <;> simp at hOffset ⊢ <;> omega)
    rw [hPoint]
    exact open_tag_constructor_engine (fetchG resources.fsBase) resources.large e ((resources.callPC+11)+16)
      offset hBytes hOffset
  · intro e
    exact shimCpu_external resources.fsBase isScalar isExternal native ⟨e,resources.entry⟩ hOpenExternal
  · intro e stream post
    rfl

/-- The loaded whole ELF supplies every byte and C address in the actual retry loop. -/
def OpenRetryRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias loopOffset : Nat) (isScalar isExternal : Int64 → Bool)
    (native : Int64 → Option (MachineState → Effects)) (resources : OpenRetryRuntimeResources)
    (a b c z qa qb qc qz ea eb ec ez : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : resources.pc=Int64.ofNat (bias+placement.virtualAddress+loopOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias resources.initial.dmem)
    (hCount : loopOffset+(if resources.large then 44 else 43) ≤ placement.size)
    (hCode : image.slice (placement.fileOffset+loopOffset) (if resources.large then 44 else 43)=
      openLoopBytes resources.large a b c z qa qb qc qz ea eb ec ez)
    (hCallPC : resources.callPC=resources.pc+.ofNat (if resources.large then 11 else 10))
    (hCallTarget : resources.entry=resources.callPC+5+rel32Offset a b c z)
    (hQueryTarget : resources.queryEntry=(resources.callPC+11)+5+rel32Offset qa qb qc qz)
    (hMode : ∀ offset, offset < (if resources.large then 44 else 43) → isScalar (resources.pc+.ofNat offset)=false)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    (hOpenExternal : isExternal resources.entry=true)
    (hQueryExternal : isExternal resources.queryEntry=false)
    (hQueryNative : native resources.queryEntry=some resources.queryRuntime) : OpenRetryContext := by
  have hLoaded := Elf.symbol_fragment_loaded image name symtab symbol load placement bias loopOffset
    (if resources.large then 44 else 43) resources.initial.dmem hSymbol hText hCount
  have hBytes : BytesAt resources.initial.dmem resources.pc.toBitVec
      (openLoopBytes resources.large a b c z qa qb qc qz ea eb ec ez) := by
    simpa only [hBase, Int64.toBitVec_ofNat', hCode] using hLoaded
  have hScope (offset : Nat) (hOffset : offset < (if resources.large then 44 else 43)) :
      Elf.ShimAddress image bias (resources.pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (loopOffset+offset) (by omega)
    simpa only [hBase, Int64.ofNat_add, Int64.add_assoc] using h
  exact resources.context image bias isScalar isExternal native a b c z qa qb qc qz ea eb ec ez
    hCallPC hBytes hCallTarget hQueryTarget hScope hMode hExternal hNative
    hOpenExternal hQueryExternal hQueryNative

end Mochi.Machine.Mmap
