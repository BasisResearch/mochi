import MochiMmap.OpenBoundary

set_option maxRecDepth 8192

namespace Mochi.Machine.Mmap

/-- Physical code, saved stack and TLS resources for the actual constructor entry. -/
structure OpenPrologueInputs
    (cpuStep : MachineState → Option Effects) (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl returnPC : Int64) (canary : UInt64)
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
  hc : BytesAt caller.dmem base.toBitVec (openPrologueBytes large ia ib ic iz oa ob oc oz)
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
  hInitTarget : initEntry = base+13+rel32Offset ia ib ic iz
  hOnceTarget : onceControl = base+51+rel32Offset oa ob oc oz
  h8 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-8#64) 8 = some w8
  h16 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-16#64) 8 = some w16
  h24 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-24#64) 8 = some w24
  h32 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-32#64) 8 = some w32

/-- Every prologue instruction executes while retaining the external stream. -/
theorem OpenPrologueInputs.boundary {World : Type}
    (cpuStep : MachineState → Option Effects) (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceControl returnPC : Int64) (canary : UInt64)
    (inputs : OpenPrologueInputs cpuStep callerOwned saveOwned prepareOwned large fsBase caller
      base initEntry onceControl returnPC canary)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=base+51 ∧
        OpenEntryReady callerOwned large fsBase caller initEntry onceControl returnPC canary t.cpu.data ∧
        t.world=world) ⟨⟨caller,base⟩,world⟩ := by
  apply runsWith_optional_world cpuStep external (base+51)
    (fun t => OpenEntryReady callerOwned large fsBase caller initEntry onceControl returnPC canary t.data)
    11 ⟨caller,base⟩ world
  exact open_prologue_boundary
    (optionalCpuEngine cpuStep) callerOwned saveOwned prepareOwned
    large fsBase caller base
    initEntry onceControl returnPC canary
    inputs.ia inputs.ib inputs.ic inputs.iz
    inputs.oa inputs.ob inputs.oc inputs.oz
    inputs.retWord inputs.oldCanary inputs.w8 inputs.w16
    inputs.w24 inputs.w32 inputs.hSaveCode inputs.hPrepareCode
    inputs.hc inputs.hProtectedSave inputs.hProtectedPrepare inputs.hCodeOwned
    inputs.hTlsOwned inputs.hCanaryOwned inputs.hReturnOwned inputs.hSaveDisjoint
    inputs.hPrepareDisjoint inputs.htls inputs.hslot inputs.hret
    inputs.hretValue inputs.hInitTarget inputs.hOnceTarget inputs.h8
    inputs.h16 inputs.h24 inputs.h32

end Mochi.Machine.Mmap
