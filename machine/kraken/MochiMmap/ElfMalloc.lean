import MochiMmap.ShimCpu
import MochiMmap.MallocPhase
import MochiMmap.ConstructorCpu
import MochiMmap.ElfFragment

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Every emitted pointer-save, null-test and branch has its scalar effects. -/
theorem malloc_result_constructor_engine (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (large : Bool) (d : MachineData) (base : Int64) (offset : Nat)
    (hBytes : BytesAt d.dmem base.toBitVec (mallocResultBytes large))
    (hOffset : offset ∈ [0,3,6]) :
    stepConstructorVectorUsing lookup ⟨d,base+.ofNat offset⟩=
      stepWith lookup ⟨d,base+.ofNat offset⟩ := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hOffset
  rcases hOffset with rfl | rfl | rfl
  · apply constructor_scalar_at lookup d base (mallocResultBytes large) 0 hBytes <;> simp [mallocResultBytes]
  · apply constructor_scalar_at lookup d base (mallocResultBytes large) 3 hBytes <;> simp [mallocResultBytes]
  · apply constructor_scalar_0f lookup ⟨d,base+.ofNat 6⟩ 0x84
    · simpa [mallocResultBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat'] using hBytes 6 (by simp [mallocResultBytes])
    · have hByte := hBytes 7 (by simp [mallocResultBytes])
      simpa [mallocResultBytes,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.add_assoc,
        show (BitVec.ofNat 64 6)+1#64=BitVec.ofNat 64 7 by decide] using hByte
    · decide

/-- Physical allocation resources supply the native ABI and writable stack. -/
structure MallocRuntimeResources (owned : BitVec 64 → Prop) (d : MachineData) (pc : Int64) where
  available : MachineData → Prop
  live : MachineData → Prop
  runtime : MachineState → Effects
  entry : Int64
  oldCall : Int
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData {d with regs := {d.regs with rdi := 32}} ((pc+5)+5))
  aligned : (nearCallData d ((pc+5)+5)).regs.rsp.toNat % 16=8
  contract : MallocContract owned available live entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  resultOwned : ∀ i, i < 12 → owned (((pc+5)+5).toBitVec+BitVec.ofNat 64 i)

/-- The checked ELF determines allocation arguments, CALL and null-result branch. -/
def MallocRuntimeResources.from_elf
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement)
    (bias argsOffset : Nat) (fsBase : BitVec 64)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (d : MachineData) (pc : Int64)
    (resources : MallocRuntimeResources owned d pc) (a b c z : UInt8)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : pc=Int64.ofNat (bias+placement.virtualAddress+argsOffset))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias d.dmem)
    (hCount : argsOffset+22 ≤ placement.size)
    (hArgsCode : image.slice (placement.fileOffset+argsOffset) 5=mallocArgsBytes)
    (hCallCode : image.slice (placement.fileOffset+(argsOffset+5)) 5=[0xe8,a,b,c,z])
    (hResultCode : image.slice (placement.fileOffset+(argsOffset+10)) 12=mallocResultBytes large)
    (hTarget : resources.entry=(pc+5)+5+rel32Offset a b c z)
    (hMode : ∀ offset, offset < 22 → isScalar (pc+.ofNat offset)=false)
    (hExternal : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNative : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hEntryExternal : isExternal resources.entry=false)
    (hEntryNative : native resources.entry=some resources.runtime) :
    MallocWorldInputs (shimCpu fsBase isScalar isExternal native) owned large fsBase d pc := by
  have hArgs := Elf.symbol_fragment_loaded image name symtab symbol load placement bias argsOffset
    5 d.dmem hSymbol hText (by omega)
  have hCall := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+5)
    5 d.dmem hSymbol hText (by omega)
  have hResult := Elf.symbol_fragment_loaded image name symtab symbol load placement bias (argsOffset+10)
    12 d.dmem hSymbol hText (by omega)
  have hScope (offset : Nat) (hOffset : offset < 22) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (argsOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 22) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
  have hArgumentBytes : BytesAt d.dmem pc.toBitVec mallocArgsBytes := by
    simpa only [hBase,Int64.toBitVec_ofNat',hArgsCode] using hArgs
  have hCallBytes : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z] := by
    simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc,
      show (Int64.toBitVec 5)=5#64 by rfl,hCallCode] using hCall
  refine {
    available := resources.available
    live := resources.live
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
    contract := resources.contract
    separate := resources.separate
    resultOwned := resources.resultOwned
    argsBytes := hArgumentBytes
    callBytes := hCallBytes
    target := hTarget
    argsCode := ?_
    callCode := ?_
    runtimeCode := ?_
    entryDistinct := ?_
    resultBytes := ?_
    resultCode := ?_
  }
  · have h := hEngine d 0 (by decide)
    simp only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) d pc mallocArgsBytes 0 hArgumentBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h := hEngine {d with regs := {d.regs with rdi := 32}} 5 (by decide)
    rw [show (Int64.ofNat 5 : Int64)=5 by rfl] at h
    rw [h]
    apply constructor_call fsBase
    simpa using hCallBytes 0 (by simp)
  · exact shimCpu_native fsBase isScalar isExternal native _ resources.runtime hEntryExternal hEntryNative
  · intro hEqual
    have hCode := hNative _ (hScope 10 (by decide))
    have hPC : pc+.ofNat 10=(pc+5)+5 := by
      simp only [Int64.add_assoc,show (5+5 : Int64)=Int64.ofNat 10 by decide]
    rw [hPC,←hEqual,hEntryNative] at hCode
    contradiction
  · simpa only [hBase,Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,
      BitVec.add_assoc,show (Int64.toBitVec 5)=5#64 by rfl,
      show (5#64+5#64)=BitVec.ofNat 64 10 by decide,hResultCode] using hResult
  · intro e offset hOffset hBytes
    have hSmall : 10+offset < 22 := by simp at hOffset; omega
    have hPoint : optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,((pc+5)+5)+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,((pc+5)+5)+.ofNat offset⟩ := by
      simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 10 : Int64)=5+5 by decide] using
        hEngine e (10+offset) hSmall
    exact hPoint.trans (malloc_result_constructor_engine (fetchG fsBase) large e ((pc+5)+5) offset hBytes hOffset)

end Mochi.Machine.Mmap

