import MochiMmap.PrologueEngine

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical prologue stack, TLS and ownership resources without C-byte or C-step fields. -/
structure PrologueRuntimeResources
    (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base returnPC : Int64) (canary : UInt64)
    where
  retWord : Int
  oldCanary : Int
  w8 : Int
  w16 : Int
  w24 : Int
  w32 : Int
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

/-- Checked range and decoder bindings derive all eleven fetched instruction equations. -/
def PrologueRuntimeResources.inputs
    (image : Elf.Input) (bias : Nat)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base returnPC : Int64) (canary : UInt64)
    (resources : PrologueRuntimeResources callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary)
    (ia ib ic iz oa ob oc oz : UInt8)
    (hScope : ∀ offset, offset < 51 → Elf.ShimAddress image bias (base+.ofNat offset))
    (hScalar : ∀ offset, offset < 51 → isScalar (base+.ofNat offset)=false)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    : OpenPrologueResources (shimCpu fsBase isScalar isExternal native)
      callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary := {
  ia := ia
  ib := ib
  ic := ic
  iz := iz
  oa := oa
  ob := ob
  oc := oc
  oz := oz
  retWord := resources.retWord
  oldCanary := resources.oldCanary
  w8 := resources.w8
  w16 := resources.w16
  w24 := resources.w24
  w32 := resources.w32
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
  hSaveCode := by
    intro d offset hOffset hBytes
    have hBound : offset < 51 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
      omega
    rw [shimCpu_mixed fsBase isScalar isExternal native ⟨d,base+.ofNat offset⟩
      (hScalar offset hBound) (hExternal _ (hScope offset hBound)) (hNative _ (hScope offset hBound))]
    exact open_save_constructor_engine (fetchG fsBase) large d base ia ib ic iz offset hBytes hOffset
  hPrepareCode := by
    intro d offset hOffset hBytes
    have hBound : 24+offset < 51 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hOffset
      omega
    have hScope' : Elf.ShimAddress image bias ((base+24)+.ofNat offset) := by
      simpa only [Int64.ofNat_add, Int64.add_assoc, show (Int64.ofNat 24 : Int64)=24 by rfl]
        using hScope (24+offset) hBound
    have hScalar' : isScalar ((base+24)+.ofNat offset)=false := by
      simpa only [Int64.ofNat_add, Int64.add_assoc, show (Int64.ofNat 24 : Int64)=24 by rfl]
        using hScalar (24+offset) hBound
    rw [shimCpu_mixed fsBase isScalar isExternal native ⟨d,(base+24)+.ofNat offset⟩
      hScalar' (hExternal _ hScope') (hNative _ hScope')]
    exact open_prepare_constructor_engine (fetchG fsBase) large d (base+24) oa ob oc oz offset hBytes hOffset
}

/-- The complete loaded ELF supplies the prologue's bytes and targets in the fixed CPU. -/
theorem PrologueRuntimeResources.from_elf {World : Type}
    (image : Elf.Input) (name : List UInt8) (symtab symbol load : Nat) (placement : Elf.Placement) (bias : Nat)
    (isScalar isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base returnPC : Int64) (canary : UInt64)
    (resources : PrologueRuntimeResources callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary)
    (ia ib ic iz oa ob oc oz : UInt8) (initEntry onceControl : Int64)
    (hName : name ∈ Elf.shimNames)
    (hSymbol : Elf.locateSymbol image name symtab symbol load=some placement)
    (hBase : base=Int64.ofNat (bias+placement.virtualAddress))
    (hText : Elf.TextLoaded image placement.textOffset placement.textAddress placement.textSize bias caller.dmem)
    (hCount : 51 ≤ placement.size)
    (hCode : image.slice placement.fileOffset 51=openPrologueBytes large ia ib ic iz oa ob oc oz)
    (hInitTarget : initEntry=base+13+rel32Offset ia ib ic iz)
    (hOnceTarget : onceControl=base+51+rel32Offset oa ob oc oz)
    (hScalar : ∀ offset, offset < 51 → isScalar (base+.ofNat offset)=false)
    (hExternal : ∀ pc, Elf.ShimAddress image bias pc → isExternal pc=false)
    (hNative : ∀ pc, Elf.ShimAddress image bias pc → native pc=none)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu (shimCpu fsBase isScalar isExternal native) external)
      (fun t => t.cpu.pc=base+51 ∧
        OpenEntryReady callerOwned large fsBase caller initEntry onceControl returnPC canary t.cpu.data ∧
        t.world=world) ⟨⟨caller,base⟩,world⟩ := by
  have hScope (offset : Nat) (hOffset : offset < 51) :
      Elf.ShimAddress image bias (base+.ofNat offset) := by
    have h := Elf.shim_symbol_span image bias name symtab symbol load placement hName hSymbol offset (by omega)
    simpa only [hBase, Int64.ofNat_add] using h
  let inputs := resources.inputs image bias isScalar isExternal native
    callerOwned saveOwned prepareOwned large fsBase caller base returnPC canary
    ia ib ic iz oa ob oc oz hScope hScalar hExternal hNative
  exact Elf.prologue_from_elf image name symtab symbol load placement bias hSymbol
    (shimCpu fsBase isScalar isExternal native) callerOwned saveOwned prepareOwned large fsBase caller
    base initEntry onceControl returnPC canary inputs hBase hText hCount hCode hInitTarget hOnceTarget external world

end Mochi.Machine.Mmap