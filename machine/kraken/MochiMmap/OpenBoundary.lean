import MochiMmap.OpenPrologue
import MochiMmap.CodeBoundary
import MochiMmap.World

namespace Mochi.Machine.Mmap

/-- Resources established by the actual constructor entry before pthread_once. -/
structure OpenEntryReady (callerOwned : BitVec 64 → Prop) (large : Bool)
    (fsBase : BitVec 64) (caller : MachineData) (initEntry onceEntry returnPC : Int64)
    (canary : UInt64) (e : MachineData) : Prop where
  registers : e.regs = (openPreparedData large (openSavedData large caller initEntry) canary onceEntry).regs
  memory : e.dmem = (openPreparedData large (openSavedData large caller initEntry) canary onceEntry).dmem
  vectors : e.zmms = caller.zmms
  stack : OpenReturnStack large e caller returnPC
  tls : Mem.loadInt e.dmem (fsBase+40#64) 8 = some canary.toNat
  savedCanary : Mem.loadInt e.dmem
    (e.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8 = some canary.toNat
  frame : ∀ p, callerOwned p → e.dmem.get? p = caller.dmem.get? p

/-- A finite entry proof stops at the actual CALL boundary while retaining
the original caller return address as a separate resource. -/
theorem open_prologue_boundary (execute : MachineState → Effects)
    (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceEntry returnPC : Int64) (canary : UInt64)
    (ia ib ic iz oa ob oc oz : UInt8) (retWord oldCanary w8 w16 w24 w32 : Int)
    (hSaveCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4,6,13,15,16,17] →
      BytesAt e.dmem base.toBitVec (openSaveBytes large ia ib ic iz) →
      execute ⟨e,base+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,base+.ofNat off⟩)
    (hPrepareCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9,17,20] →
      BytesAt e.dmem (base+24).toBitVec (openPrepareBytes large oa ob oc oz) →
      execute ⟨e,(base+24)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(base+24)+.ofNat off⟩)
    (hc : BytesAt caller.dmem base.toBitVec (openPrologueBytes large ia ib ic iz oa ob oc oz))
    (hProtectedSave : ∀ p, callerOwned p → saveOwned p)
    (hProtectedPrepare : ∀ p, callerOwned p → prepareOwned p)
    (hCodeOwned : ∀ i, i < 51 → callerOwned (base.toBitVec+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → callerOwned (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → saveOwned (caller.regs.rsp.toBitVec-48#64+BitVec.ofNat 64 i))
    (hReturnOwned : ∀ off : Nat, off ∈ [0,8,16,24,32] → ∀ i, i < 8 →
      prepareOwned (caller.regs.rsp.toBitVec-32#64+BitVec.ofNat 64 off+BitVec.ofNat 64 i))
    (hSaveDisjoint : ∀ off : Nat, off ∈ [8,16,24,32] → ∀ p, saveOwned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-BitVec.ofNat 64 off+BitVec.ofNat 64 j)
    (hPrepareDisjoint : ∀ p, prepareOwned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-48#64+BitVec.ofNat 64 j)
    (htls : Mem.loadInt caller.dmem (fsBase+40#64) 8 = some canary.toNat)
    (hslot : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-48#64) 8 = some oldCanary)
    (hret : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8 = some retWord)
    (hretValue : BitVec.ofInt 64 retWord = returnPC.toBitVec)
    (hInitTarget : initEntry = base+13+rel32Offset ia ib ic iz)
    (hOnceTarget : onceEntry = base+51+rel32Offset oa ob oc oz)
    (h8 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-32#64) 8 = some w32) :
    runsWith execute (base+51)
      (fun t => OpenEntryReady callerOwned large fsBase caller initEntry onceEntry returnPC canary t.data)
      11 ⟨caller,base⟩ := by
  refine open_prologue_continuation execute callerOwned saveOwned prepareOwned large fsBase caller
    base initEntry onceEntry (base+51) returnPC canary ia ib ic iz oa ob oc oz retWord oldCanary w8 w16 w24 w32
    0 _ hSaveCode hPrepareCode hc hProtectedSave hProtectedPrepare hCodeOwned hTlsOwned hCanaryOwned
    hReturnOwned hSaveDisjoint hPrepareDisjoint htls hslot hret hretValue hInitTarget hOnceTarget
    (fun off hoff => code_offset_ne base off 51 hoff (by decide)) h8 h16 h24 h32 ?_
  intro e hregs hmem hvec hstack htls hsaved hframe
  simpa only [runsWith,↓reduceIte] using
    (OpenEntryReady.mk hregs hmem hvec hstack htls hsaved hframe)

/-- The proved entry block retains all external state when executed before
its first world-sensitive library call. -/
theorem open_prologue_world {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (callerOwned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (caller : MachineData) (base initEntry onceEntry returnPC : Int64)
    (canary : UInt64) (world : World)
    (h : runsWith (optionalCpuEngine cpuStep) (base+51)
      (fun t => OpenEntryReady callerOwned large fsBase caller initEntry onceEntry returnPC canary t.data)
      11 ⟨caller,base⟩) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc = base+51 ∧
        OpenEntryReady callerOwned large fsBase caller initEntry onceEntry returnPC canary t.cpu.data ∧
        t.world = world) ⟨⟨caller,base⟩,world⟩ := by
  exact runsWith_optional_world cpuStep external (base+51) _ 11 ⟨caller,base⟩ world h

end Mochi.Machine.Mmap
