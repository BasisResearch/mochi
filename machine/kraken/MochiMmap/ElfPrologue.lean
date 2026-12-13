import MochiMmap.OpenPrologueInputs
import MochiMmap.ElfText

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Stack, TLS, ownership and fetched-engine resources without assumed C bytes or targets. -/
structure OpenPrologueResources
    (cpuStep : MachineState → Option Effects) (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base returnPC : Int64) (canary : UInt64)
    where
  ia : UInt8
  ib : UInt8
  ic : UInt8
  iz : UInt8
  oa : UInt8
  ob : UInt8
  oc : UInt8
  oz : UInt8
  retWord : Int
  oldCanary : Int
  w8 : Int
  w16 : Int
  w24 : Int
  w32 : Int
  hSaveCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4,6,13,15,16,17] →
      BytesAt e.dmem base.toBitVec (openSaveBytes large ia ib ic iz) →
      optionalCpuEngine cpuStep ⟨e,base+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,base+.ofNat off⟩
  hPrepareCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9,17,20] →
      BytesAt e.dmem (base+24).toBitVec (openPrepareBytes large oa ob oc oz) →
      optionalCpuEngine cpuStep ⟨e,(base+24)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(base+24)+.ofNat off⟩
  hProtectedSave : ∀ p, callerOwned p → saveOwned p
  hProtectedPrepare : ∀ p, callerOwned p → prepareOwned p
  hCodeOwned : ∀ i, i < 51 → callerOwned (base.toBitVec+BitVec.ofNat 64 i)
  hTlsOwned : ∀ i, i < 8 → callerOwned (fsBase+40#64+BitVec.ofNat 64 i)
  hCanaryOwned : ∀ i, i < 8 → saveOwned (caller.regs.rsp.toBitVec-48#64+BitVec.ofNat 64 i)
  hReturnOwned : ∀ off : Nat, off ∈ [0,8,16,24,32] → ∀ i, i < 8 →
      prepareOwned (caller.regs.rsp.toBitVec-32#64+BitVec.ofNat 64 off+BitVec.ofNat 64 i)
  hSaveDisjoint : ∀ off : Nat, off ∈ [8,16,24,32] → ∀ p, saveOwned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-BitVec.ofNat 64 off+BitVec.ofNat 64 j
  hPrepareDisjoint : ∀ p, prepareOwned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-48#64+BitVec.ofNat 64 j
  htls : Mem.loadInt caller.dmem (fsBase+40#64) 8 = some canary.toNat
  hslot : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-48#64) 8 = some oldCanary
  hret : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8 = some retWord
  hretValue : BitVec.ofInt 64 retWord = returnPC.toBitVec
  h8 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-8#64) 8 = some w8
  h16 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-16#64) 8 = some w16
  h24 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-24#64) 8 = some w24
  h32 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-32#64) 8 = some w32

/-- Independently supplied exact code and linked targets instantiate the existing entry proof. -/
theorem OpenPrologueResources.boundary {World : Type}
    (cpuStep : MachineState → Option Effects) (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base returnPC : Int64) (canary : UInt64)
    (resources : OpenPrologueResources cpuStep callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary)
    (initEntry onceControl : Int64)
    (hc : BytesAt caller.dmem base.toBitVec
      (openPrologueBytes large resources.ia resources.ib resources.ic resources.iz resources.oa resources.ob resources.oc resources.oz))
    (hInitTarget : initEntry=base+13+rel32Offset resources.ia resources.ib resources.ic resources.iz)
    (hOnceTarget : onceControl=base+51+rel32Offset resources.oa resources.ob resources.oc resources.oz)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=base+51 ∧
        OpenEntryReady callerOwned large fsBase caller initEntry onceControl returnPC canary t.cpu.data ∧
        t.world=world) ⟨⟨caller,base⟩,world⟩ := by
  let inputs : OpenPrologueInputs cpuStep callerOwned saveOwned prepareOwned large fsBase caller
      base initEntry onceControl returnPC canary := {
    ia := resources.ia
    ib := resources.ib
    ic := resources.ic
    iz := resources.iz
    oa := resources.oa
    ob := resources.ob
    oc := resources.oc
    oz := resources.oz
    retWord := resources.retWord
    oldCanary := resources.oldCanary
    w8 := resources.w8
    w16 := resources.w16
    w24 := resources.w24
    w32 := resources.w32
    hSaveCode := resources.hSaveCode
    hPrepareCode := resources.hPrepareCode
    hProtectedSave := resources.hProtectedSave
    hProtectedPrepare := resources.hProtectedPrepare
    hCodeOwned := resources.hCodeOwned
    hTlsOwned := resources.hTlsOwned
    hCanaryOwned := resources.hCanaryOwned
    hReturnOwned := resources.hReturnOwned
    hSaveDisjoint := resources.hSaveDisjoint
    hPrepareDisjoint := resources.hPrepareDisjoint
    htls := resources.htls
    hslot := resources.hslot
    hret := resources.hret
    hretValue := resources.hretValue
    h8 := resources.h8
    h16 := resources.h16
    h24 := resources.h24
    h32 := resources.h32
    hc := hc
    hInitTarget := hInitTarget
    hOnceTarget := hOnceTarget
  }
  exact inputs.boundary cpuStep callerOwned saveOwned prepareOwned large fsBase caller
    base initEntry onceControl returnPC canary external world

namespace Elf

/-- The exact complete ELF supplies every C byte of the eleven-instruction entry. -/
theorem prologue_from_elf {World : Type}
    (image : Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Placement) (bias : Nat)
    (hSymbol : locateSymbol image name symtab symbol load=some placement)
    (cpuStep : MachineState → Option Effects) (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl returnPC : Int64) (canary : UInt64)
    (resources : OpenPrologueResources cpuStep callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress))
    (hText : TextLoaded image placement.textOffset placement.textAddress placement.textSize bias caller.dmem)
    (hCount : 51 ≤ placement.size)
    (hCode : image.slice placement.fileOffset 51=
      openPrologueBytes large resources.ia resources.ib resources.ic resources.iz resources.oa resources.ob resources.oc resources.oz)
    (hInitTarget : initEntry=base+13+rel32Offset resources.ia resources.ib resources.ic resources.iz)
    (hOnceTarget : onceControl=base+51+rel32Offset resources.oa resources.ob resources.oc resources.oz)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=base+51 ∧
        OpenEntryReady callerOwned large fsBase caller initEntry onceControl returnPC canary t.cpu.data ∧
        t.world=world) ⟨⟨caller,base⟩,world⟩ := by
  have hLoaded := symbol_prefix_loaded image name symtab symbol load placement bias 51 caller.dmem hSymbol hText hCount
  have hBytes : BytesAt caller.dmem base.toBitVec
      (openPrologueBytes large resources.ia resources.ib resources.ic resources.iz resources.oa resources.ob resources.oc resources.oz) := by
    simpa only [hBase,Int64.toBitVec_ofNat',hCode] using hLoaded
  exact resources.boundary cpuStep callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary
    initEntry onceControl hBytes hInitTarget hOnceTarget external world

end Elf
end Mochi.Machine.Mmap
