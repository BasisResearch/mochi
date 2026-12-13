import MochiMmap.PrologueResources
import MochiMmap.OnceResources
import MochiMmap.DecoderRanges

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Protecting every loaded text address preserves the complete ELF code relation. -/
theorem Elf.TextLoaded.frame (image : Elf.Input) (offset address size bias : Nat)
    (owned : BitVec 64 → Prop) (before after : DataMem)
    (hText : Elf.TextLoaded image offset address size bias before)
    (hOwned : ∀ index, index < size → owned (BitVec.ofNat 64 (bias+address+index)))
    (hFrame : ∀ p, owned p → after.get? p=before.get? p) :
    Elf.TextLoaded image offset address size bias after := by
  intro index hIndex
  exact (hFrame _ (hOwned index hIndex)).trans (hText index hIndex)

/-- The fixed CPU executes the actual entry and once call, retaining the original
caller frame and the represented class for either native once outcome. -/
theorem constructor_entry_from_elf {World : Type}
    (image : Elf.Input) (bias : Nat)
    (openSymtab openSymbol openLoad : Nat) (openPlacement : Elf.Placement)
    (initSymtab initSymbol initLoad : Nat) (initPlacement : Elf.Placement)
    (fsBase : BitVec 64) (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned saveOwned prepareOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime onceRuntime : MachineState → Effects) (caller : MachineData) (large : Bool)
    (base initEntry onceControl onceEntry foreachEntry finalizerEntry registerEntry slot callbackReturn stop : Int64)
    (canary : UInt64) (live : MachineData → UInt64 → Prop)
    (prologue : PrologueRuntimeResources owned saveOwned prepareOwned large fsBase caller base stop canary)
    (once : ∀ e, OpenEntryReady owned large fsBase caller initEntry onceControl stop canary e →
      OnceRuntimeResources (shimCpu fsBase (initializerScalar initEntry) isExternal native)
        external world owned preserved preResources available runtime e (base+51) onceEntry
        initEntry foreachEntry finalizerEntry registerEntry slot callbackReturn live (Elf.ShimAddress image bias))
    (ia ib ic iz oa ob oc oz : UInt8) (pa pb pc pz : UInt8)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8)
    (hOpen : Elf.locateSymbol image "mochi_mmap_open".toUTF8.data.toList
      openSymtab openSymbol openLoad=some openPlacement)
    (hInit : Elf.locateSymbol image "map_init".toUTF8.data.toList
      initSymtab initSymbol initLoad=some initPlacement)
    (hBase : base=Int64.ofNat (bias+openPlacement.virtualAddress))
    (hInitBase : initEntry=Int64.ofNat (bias+initPlacement.virtualAddress))
    (hText : Elf.TextLoaded image openPlacement.textOffset openPlacement.textAddress openPlacement.textSize bias caller.dmem)
    (hTextOwned : ∀ index, index < openPlacement.textSize →
      owned (BitVec.ofNat 64 (bias+openPlacement.textAddress+index)))
    (hCallbackText : ∀ e (hReady : OpenEntryReady owned large fsBase caller initEntry onceControl stop canary e),
      ∀ callback, (once e hReady).ready callback → Elf.TextLoaded image
        initPlacement.textOffset initPlacement.textAddress initPlacement.textSize bias callback.dmem)
    (hOpenCount : 56 ≤ openPlacement.size) (hInitCount : 39 ≤ initPlacement.size)
    (hPrologueCode : image.slice openPlacement.fileOffset 51=openPrologueBytes large ia ib ic iz oa ob oc oz)
    (hCallCode : image.slice (openPlacement.fileOffset+51) 5=[0xe8,pa,pb,pc,pz])
    (hInitCode : image.slice initPlacement.fileOffset 39=initBytes fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd)
    (hInitTarget : initEntry=base+13+rel32Offset ia ib ic iz)
    (hControlTarget : onceControl=base+51+rel32Offset oa ob oc oz)
    (hCallTarget : onceEntry=(base+51)+5+rel32Offset pa pb pc pz)
    (hForeach : foreachEntry=initEntry+15+rel32Offset fa fb fc fd)
    (hFinalizer : finalizerEntry=initEntry+22+rel32Offset za zb zc zd)
    (hRegister : registerEntry=initEntry+27+rel32Offset ca cb cc cd)
    (hSlot : slot=initEntry+34+rel32Offset sa sb sc sd)
    (hOrder : initPlacement.virtualAddress+39 ≤ openPlacement.virtualAddress)
    (hBound : openPlacement.virtualAddress+openPlacement.size ≤ 2^64)
    (hExternal : ∀ p, Elf.ShimAddress image bias p → isExternal p=false)
    (hNative : ∀ p, Elf.ShimAddress image bias p → native p=none)
    (hRegisterExternal : isExternal registerEntry=false) (hRegisterNative : native registerEntry=some runtime)
    (hOnceNative : native onceEntry=some onceRuntime) :
    Eventually (worldWithCpu (shimCpu fsBase (initializerScalar initEntry) isExternal native) external)
      (fun final => ∃ saved : MachineData,
        OpenEntryReady owned large fsBase caller initEntry onceControl stop canary saved ∧
        final.cpu.pc=(base+51)+5 ∧
        OnceNativeReturn owned saved slot foreachEntry finalizerEntry live final.cpu ∧ final.world=world)
      ⟨⟨caller,base⟩,world⟩ := by
  have hMixed (index : Nat) (hIndex : index < openPlacement.size) :
      initializerScalar initEntry (base+.ofNat index)=false := by
    have h := initializerScalar_constructor bias initPlacement.virtualAddress openPlacement.virtualAddress
      openPlacement.size index hOrder hBound hIndex
    simpa only [hBase, hInitBase, Int64.ofNat_add] using h
  have hPrologue := prologue.from_elf image "mochi_mmap_open".toUTF8.data.toList
    openSymtab openSymbol openLoad openPlacement bias (initializerScalar initEntry) isExternal native
    owned saveOwned prepareOwned large fsBase caller base stop canary
    ia ib ic iz oa ob oc oz initEntry onceControl (by decide) hOpen hBase hText (by omega)
    hPrologueCode hInitTarget hControlTarget (fun index hIndex => hMixed index (by omega))
    hExternal hNative external world
  refine eventually_trans _ _ _ _ hPrologue ?_
  intro state hState
  rcases state with ⟨⟨saved,nextPC⟩,nextWorld⟩
  rcases hState with ⟨hPC,hReady,hWorld⟩
  dsimp only at hPC hWorld
  subst nextPC nextWorld
  have hCurrentText := Elf.TextLoaded.frame image openPlacement.textOffset openPlacement.textAddress
    openPlacement.textSize bias owned caller.dmem saved.dmem hText hTextOwned hReady.frame
  have hCallBase : base+51=Int64.ofNat (bias+openPlacement.virtualAddress+51) := by
    simp only [hBase, Int64.ofNat_add]
    rfl
  have hCallMixed : initializerScalar initEntry (base+51)=false := by
    simpa only [show (Int64.ofNat 51 : Int64)=51 by rfl] using hMixed 51 (by omega)
  have hOnce := (once saved hReady).from_elf image bias
    openSymtab openSymbol openLoad openPlacement initSymtab initSymbol initLoad initPlacement 51
    fsBase (initializerScalar initEntry) isExternal native external world owned preserved preResources
    available runtime saved (base+51) onceEntry initEntry foreachEntry finalizerEntry registerEntry slot callbackReturn live
    pa pb pc pz fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd
    hOpen hInit hCallBase hInitBase hCurrentText (hCallbackText saved hReady) hOpenCount hInitCount
    hCallCode hInitCode hCallTarget hForeach hFinalizer hRegister hSlot
    (initializerScalar_inside initEntry) hCallMixed hExternal hNative hRegisterExternal hRegisterNative
    onceRuntime hOnceNative
  apply eventually_weaken _ _ _ _ ?_ hOnce
  intro final hFinal
  exact ⟨saved,hReady,hFinal⟩

end Mochi.Machine.Mmap
