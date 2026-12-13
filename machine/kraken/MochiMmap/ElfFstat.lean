import MochiMmap.ShimCpu
import MochiMmap.FstatPrepared
import MochiMmap.ConstructorCpu
import MochiMmap.ElfFragment

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Both emitted stat argument moves retain their scalar effects. -/
theorem stat_prepare_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (statPrepareBytes large))
    (hOffset : offset ∈ [0,if large then 5 else 3]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩ =
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  cases large <;> (
    simp only [Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hOffset
    rcases hOffset with rfl | rfl <;>
      apply constructor_scalar_at lookup d base (statPrepareBytes _) _ hBytes <;>
      simp [statPrepareBytes])

/-- The actual fstat test and branch retain their scalar effects. -/
theorem stat_result_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (statResultBytes large))
    (hOffset : offset ∈ [0,2]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩ =
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl
  · apply constructor_scalar_at lookup d base (statResultBytes large) 0 hBytes <;>
      simp [statResultBytes]
  · apply constructor_scalar_0f lookup ⟨d,base+.ofNat 2⟩ 0x85
    · simpa [statResultBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat'] using hBytes 2 (by simp [statResultBytes])
    · have hByte := hBytes 3 (by simp [statResultBytes])
      simpa [statResultBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.add_assoc,
        show (BitVec.ofNat 64 2)+1#64=BitVec.ofNat 64 3 by decide] using hByte
    · decide

/-- Physical native fstat resources omit C bytes and instruction equations. -/
structure FstatRuntimeResources (owned : BitVec 64 → Prop)
    (d : MachineData) (pc : Int64) (size : UInt64) (fd : UInt32) where
  available : MachineData → Prop
  live : MachineData → Prop
  errnoAddress : UInt64
  runtime : MachineState → Effects
  entry : Int64
  oldCall : Int
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData d (pc+5))
  aligned : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8
  descriptor : (nearCallData d (pc+5)).regs.rdi.toUInt32=fd
  contract : FstatContract owned available live errnoAddress size fd entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  resultOwned : ∀ i, i < 8 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i)

/-- Complete loaded ELF bytes supply the fixed CPU's fstat CALL and result branch. -/
def FstatRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias callOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (d : MachineData) (pc : Int64) (size : UInt64) (fd : UInt32)
    (resources : FstatRuntimeResources owned d pc size fd) (a b c z : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+callOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : callOffset+13 ≤ placement.size)
    (hCallCode : image.slice (placement.fileOffset+callOffset) 5=[0xe8,a,b,c,z])
    (hResultCode : image.slice (placement.fileOffset+(callOffset+5)) 8=statResultBytes large)
    (hTarget : resources.entry=pc+5+rel32Offset a b c z)
    (hMode : ∀ offset, offset < 13 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hEntryExternal : isExternal resources.entry=false)
    (hEntryNative : native resources.entry=some resources.runtime) :
    FstatWorldInputs (shimCpu fsBase isScalar isExternal native) owned large fsBase d pc size fd := by
  have hCall := Elf.symbol_fragment_loaded image name symtab symbol load placement bias callOffset
    5 d.dmem hSymbol hText (by omega)
  have hResult := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (callOffset+5)
    8 d.dmem hSymbol hText hCount
  have hScope (offset : Nat) (hOffset : offset < 13) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (callOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 13) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  refine {
    available := resources.available
    live := resources.live
    errnoAddress := resources.errnoAddress
    runtime := resources.runtime
    entry := resources.entry
    a := a
    b := b
    c := c
    z := z
    oldCall := resources.oldCall
    slot := resources.slot
    ready := resources.ready
    aligned := resources.aligned
    descriptor := resources.descriptor
    contract := resources.contract
    separate := resources.separate
    resultOwned := resources.resultOwned
    callCode := ?_
    callBytes := ?_
    runtimeCode := ?_
    target := hTarget
    entryDistinct := ?_
    resultBytes := ?_
    resultCode := ?_
  }
  · have h := hEngine d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    rw [h]
    apply constructor_call fsBase
    have hBytes : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z] := by
      simpa only [hBase,Int64.toBitVec_ofNat',hCallCode] using hCall
    simpa using hBytes 0 (by simp)
  · simpa only [hBase,Int64.toBitVec_ofNat',hCallCode] using hCall
  · exact shimCpu_native fsBase isScalar isExternal native _ resources.runtime hEntryExternal hEntryNative
  · intro hEqual
    have hCode := hNative _ (hScope 5 (by decide))
    rw [show (Int64.ofNat 5 : Int64)=5 by rfl,←hEqual,hEntryNative] at hCode
    contradiction
  · simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,
      BitVec.add_assoc,show (Int64.toBitVec 5)=5#64 by rfl,hResultCode] using hResult
  · intro e offset hOffset hBytes
    have hSmall : 5+offset < 13 := by simp at hOffset; omega
    have hPoint : optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,(pc+5)+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,(pc+5)+.ofNat offset⟩ := by
      simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 5 : Int64)=5 by rfl] using
        hEngine e (5+offset) hSmall
    exact hPoint.trans (stat_result_constructor_engine (fetchG fsBase) large e (pc+5) offset hBytes hOffset)

/-- Loaded ELF bytes determine both descriptor and stat-buffer argument moves. -/
theorem StatPrepareInputs.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias prepareOffset : Nat) (large : Bool) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (d : MachineData) (pc : Int64)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+prepareOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : prepareOffset+(if large then 7 else 5) ≤ placement.size)
    (hCode : image.slice (placement.fileOffset+prepareOffset) (if large then 7 else 5)=statPrepareBytes large)
    (hMode : ∀ offset, offset < (if large then 7 else 5) → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none) :
    StatPrepareInputs (shimCpu fsBase isScalar isExternal native) large fsBase d pc := by
  have hLoaded := Elf.symbol_fragment_loaded image name symtab symbol load placement bias prepareOffset
    (if large then 7 else 5) d.dmem hSymbol hText hCount
  refine ⟨?_,?_⟩
  · intro e offset hOffset hBytes
    have hBound : offset < (if large then 7 else 5) := by
      cases large <;> simp at hOffset ⊢ <;> omega
    have hScope : Elf.ShimAddress image bias (pc+.ofNat offset) := by
      have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
        (prepareOffset+offset) (by omega)
      simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
    exact (shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hBound)
      (hExternal _ hScope) (hNative _ hScope)).trans
      (stat_prepare_constructor_engine (fetchG fsBase) large e pc offset hBytes hOffset)
  · simpa only [hBase,Int64.toBitVec_ofNat',hCode] using hLoaded

end Mochi.Machine.Mmap


