import MochiMmap.ConstructorCpu
import MochiMmap.MmapPhase

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- Mmap code bytes, ordinary caller resources and native ABI premises without C-step assumptions. -/
structure MmapResources (owned : BitVec 64 → Prop) (large : Bool)
    (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32) where
  available : MachineData → Prop
  live : MachineData → Prop
  errnoAddress : UInt64
  runtime : MachineState → Effects
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCall : Int
  hcArgs : BytesAt d.dmem pc.toBitVec mmapArgsBytes
  hcCall : BytesAt d.dmem (pc+21).toBitVec [0xe8,a,b,c,z]
  hcResult : BytesAt d.dmem (pc+26).toBitVec (mmapResultBytes large)
  ht : entry = pc+26+rel32Offset a b c z
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall
  hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  hResultOwned : ∀ i, i < 10 → owned ((pc+26).toBitVec+BitVec.ofNat 64 i)
  havailable : ∀ af : Bool, available (nearCallData (mmapArgsData d af) (pc+26))
  halign : (nearCallData d (pc+26)).regs.rsp.toNat % 16 = 8
  hsize : d.regs.r12.toNat = bytes.size
  hfd : d.regs.rbx.toUInt32 = fd
  hcontract : LibcMmapContract owned available live errnoAddress bytes fd entry runtime
  hLiveFrame : ∀ e newer : MachineData, newer.dmem = e.dmem →
      newer.regs.rsp = e.regs.rsp → live e → live newer
  hReturnDistinct : entry ≠ pc+26

/-- The checked C address spans and complete fetched engine discharge every mmap code premise. -/
def MmapResources.inputs
    (image : Elf.Input) (bias : Nat) (fsBase : BitVec 64)
    (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32)
    (resources : MmapResources owned large d pc bytes fd)
    (hExternalCode : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNativeCode : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hArgsAddress : ∀ offset, offset ∈ [0,3,5,8,13,18] → Elf.ShimAddress image bias (pc+.ofNat offset))
    (hCallAddress : Elf.ShimAddress image bias (pc+21))
    (hResultAddress : ∀ offset, offset ∈ [0,4] → Elf.ShimAddress image bias ((pc+26)+.ofNat offset))
    (hExternalEntry : isExternal resources.entry=false)
    (hNativeEntry : native resources.entry=some resources.runtime)
    : MmapWorldInputs (constructorCpu fsBase isExternal native) owned large fsBase d pc bytes fd := {
  available := resources.available
  live := resources.live
  errnoAddress := resources.errnoAddress
  runtime := resources.runtime
  entry := resources.entry
  a := resources.a
  b := resources.b
  c := resources.c
  z := resources.z
  oldCall := resources.oldCall
  hcArgs := resources.hcArgs
  hcCall := resources.hcCall
  hcResult := resources.hcResult
  ht := resources.ht
  hslot := resources.hslot
  hseparate := resources.hseparate
  hResultOwned := resources.hResultOwned
  havailable := resources.havailable
  halign := resources.halign
  hsize := resources.hsize
  hfd := resources.hfd
  hcontract := resources.hcontract
  hLiveFrame := resources.hLiveFrame
  hReturnDistinct := resources.hReturnDistinct
  hcodeArgs := by
    intro e offset hOffset hBytes
    rw [constructorCpu_shim image bias fsBase isExternal native hExternalCode hNativeCode
      ⟨e,pc+.ofNat offset⟩ (hArgsAddress offset hOffset)]
    exact mmap_args_constructor_engine (fetchG fsBase) e pc offset hBytes hOffset
  hcodeCall := by
    intro e hBytes
    rw [constructorCpu_shim image bias fsBase isExternal native hExternalCode hNativeCode
      ⟨e,pc+21⟩ hCallAddress]
    apply constructor_call fsBase ⟨e,pc+21⟩
    simpa using hBytes 0 (by simp)
  hruntime := by
    intro e
    exact constructorCpu_native fsBase isExternal native ⟨e,resources.entry⟩ resources.runtime hExternalEntry hNativeEntry
  hcodeResult := by
    intro e offset hOffset hBytes
    rw [constructorCpu_shim image bias fsBase isExternal native hExternalCode hNativeCode
      ⟨e,(pc+26)+.ofNat offset⟩ (hResultAddress offset hOffset)]
    exact mmap_result_constructor_engine (fetchG fsBase) large e (pc+26) offset hBytes hOffset
}

/-- Both actual mmap outcomes execute from physical resources in the fixed fetched model. -/
theorem MmapResources.classify {World : Type}
    (image : Elf.Input) (bias : Nat) (fsBase : BitVec 64)
    (isExternal : Int64 → Bool) (native : Int64 → Option (MachineState → Effects))
    (owned : BitVec 64 → Prop) (large : Bool) (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32)
    (resources : MmapResources owned large d pc bytes fd)
    (hExternalCode : ∀ address, Elf.ShimAddress image bias address → isExternal address=false)
    (hNativeCode : ∀ address, Elf.ShimAddress image bias address → native address=none)
    (hArgsAddress : ∀ offset, offset ∈ [0,3,5,8,13,18] → Elf.ShimAddress image bias (pc+.ofNat offset))
    (hCallAddress : Elf.ShimAddress image bias (pc+21))
    (hResultAddress : ∀ offset, offset ∈ [0,4] → Elf.ShimAddress image bias ((pc+26)+.ofNat offset))
    (hExternalEntry : isExternal resources.entry=false)
    (hNativeEntry : native resources.entry=some resources.runtime)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu (constructorCpu fsBase isExternal native) external)
      (fun t => ∃ af : Bool,
        t.cpu.pc=(if t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64
          then mmapResultTarget large (pc+26) else pc+36) ∧
        LibcMmapReturn owned resources.live resources.errnoAddress bytes
          (nearCallData (mmapArgsData d af) (pc+26)) t.cpu ∧
        t.cpu.data.status.zf=(t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64) ∧
        t.world=world) ⟨⟨d,pc⟩,world⟩ := by
  let inputs := resources.inputs image bias fsBase isExternal native owned large d pc bytes fd
    hExternalCode hNativeCode hArgsAddress hCallAddress hResultAddress hExternalEntry hNativeEntry
  exact inputs.classify (constructorCpu fsBase isExternal native) owned large fsBase d pc bytes fd external world


end Mochi.Machine.Mmap
