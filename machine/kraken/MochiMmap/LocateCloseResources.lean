import MochiMmap.ShimCpu
import MochiMmap.ConstructorCpu
import MochiMmap.ElfFragment
import MochiMmap.ErrorCleanupIO

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical errno-location and close resources for the compiled error cleanup. -/
structure LocateCloseRuntimeResources (owned : BitVec 64 → Prop)
    (d : MachineData) (pc stop : Int64) (fd number : UInt32) where
  queryOwned : BitVec 64 → Prop
  live : MachineData → Prop
  closeAvailable : MachineData → Prop
  errnoAddress : UInt64
  queryRuntime : MachineState → Effects
  closeRuntime : MachineState → Effects
  queryEntry : Int64
  closeEntry : Int64
  oldCall : Int
  hArgsOwned : ∀ i, i < 2 → queryOwned ((pc+5).toBitVec+BitVec.ofNat 64 i)
  hSaveOwned : ∀ i, i < 3 → queryOwned (((pc+5)+2).toBitVec+BitVec.ofNat 64 i)
  hCloseOwned : ∀ i, i < 5 → queryOwned ((((pc+5)+2)+3).toBitVec+BitVec.ofNat 64 i)
  hErrnoOwned : ∀ i, i < 4 → queryOwned (errnoAddress.toBitVec+BitVec.ofNat 64 i)
  hInclude : ∀ p, owned p → queryOwned p
  hSeparate : ∀ p, queryOwned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  hsQueryEntry : queryEntry ≠ stop
  hsCloseEntry : closeEntry ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  havailable : live (nearCallData d (pc+5))
  halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8
  herrno : Mem.loadInt d.dmem errnoAddress.toBitVec 4=some (number.toNat : Int)
  hfd : d.regs.rbx.toUInt32=fd
  hqueryContract : ErrnoLocationContract queryOwned live errnoAddress queryEntry queryRuntime
  hcloseContract : LibcCloseContract owned closeAvailable live fd closeEntry closeRuntime
  hLiveSlot : ∀ e, OpenLoopFrame queryOwned d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word
  hCloseAvailable : ∀ e, OpenLoopFrame queryOwned d e → live e →
      closeAvailable (nearCallData (savedErrnoData (closeArgsData e) number) ((((pc+5)+2)+3)+5))

/-- Whole ELF bytes determine every query, move, errno capture and close CALL. -/
def LocateCloseRuntimeResources.from_elf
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
    (hCloseNative : native resources.closeEntry=some resources.closeRuntime) :
    LocateCloseInputs (optionalCpuEngine (shimCpu fsBase isScalar isExternal native)) owned fsBase d pc stop fd number := by
  have hScope (offset : Nat) (hOffset : offset < 15) : Elf.ShimAddress image bias (pc+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol
      (queryOffset+offset) (by omega)
    simpa only [hBase,Int64.ofNat_add,Int64.add_assoc] using h
  have hEngine (e : MachineData) (offset : Nat) (hOffset : offset < 15) :
      optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,pc+.ofNat offset⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,pc+.ofNat offset⟩ :=
    shimCpu_mixed fsBase isScalar isExternal native _ (hMode offset hOffset)
      (hExternal _ (hScope offset hOffset)) (hNative _ (hScope offset hOffset))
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
  · exact shimCpu_native fsBase isScalar isExternal native _ resources.queryRuntime hQueryExternal hQueryNative
  · intro e hBytes
    have h := hEngine e 5 (by decide)
    rw [show (Int64.ofNat 5 : Int64)=5 by rfl] at h
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) e (pc+5) closeArgsBytes 0 hBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e hBytes
    have h : optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,(pc+5)+2⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,(pc+5)+2⟩ := by
      simpa only [Int64.add_assoc,show (5+2 : Int64)=Int64.ofNat 7 by decide] using hEngine e 7 (by decide)
    apply h.trans
    simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
      constructor_scalar_at (fetchG fsBase) e ((pc+5)+2) savedErrnoBytes 0 hBytes
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro e hBytes
    have h : optionalCpuEngine (shimCpu fsBase isScalar isExternal native) ⟨e,((pc+5)+2)+3⟩=
        stepConstructorVectorUsing (fetchG fsBase) ⟨e,((pc+5)+2)+3⟩ := by
      simpa only [Int64.add_assoc,show (5+(2+3) : Int64)=Int64.ofNat 10 by decide] using hEngine e 10 (by decide)
    rw [h]
    apply constructor_call fsBase
    simpa using hBytes 0 (by simp)
  · intro e
    exact shimCpu_native fsBase isScalar isExternal native _ resources.closeRuntime hCloseExternal hCloseNative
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

