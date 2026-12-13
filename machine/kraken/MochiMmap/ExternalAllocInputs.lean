import MochiMmap.IOFrame

namespace Mochi.Machine.Mmap

/-- Concrete resources and runtime equations for the complete VEX success tail. -/
structure ExternalVexInputs
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64)
    (d : MachineData)
    (caller : MachineData)
    (classPointer : UInt64)
    (mapped : UInt64)
    (size : UInt64)
    (byte : BitVec 64 → UInt8)
    (pc : Int64)
    (stop : Int64) where
  available : MachineData → Prop
  runtime : MachineState → Effects
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCallSlot : Int
  hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩
  hcall : execute ⟨objectAllocArgsData true d,pc+5⟩=
            stepWith fetchF ⟨objectAllocArgsData true d,pc+5⟩
  hruntime : execute ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩=
            runtime ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩
  hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
            BytesAt e.dmem (pc+5+5).toBitVec (externalAllocGuardBytes false) →
            execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩
  hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes true)
  hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z]
  hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (externalAllocGuardBytes false)
  hGuardOwned : ∀ i, i < (externalAllocGuardBytes false).length →
            owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i)
  hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
            p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j
  ht : entry=pc+5+5+rel32Offset a b c z
  hsArgs : pc ≠ stop
  hsCall : pc+5 ≠ stop
  hsEntry : entry ≠ stop
  hsGuard : ∀ off : Nat, off ∈ [0,3,6] → (pc+5+5)+.ofNat off ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot
  havailable : available (nearCallData (objectAllocArgsData true d) (pc+5+5))
  halign : (nearCallData (objectAllocArgsData true d) (pc+5+5)).regs.rsp.toNat % 16=8
  hcontract : AllocAbiContract owned available entry runtime
  hwrap : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,15,18,24] →
            BytesAt e.dmem (pc+22).toBitVec externalVexWrapBytes →
            execute ⟨e,(pc+22)+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,(pc+22)+.ofNat off⟩
  hcWrap : BytesAt d.dmem (pc+22).toBitVec externalVexWrapBytes
  hWrapOwned : ∀ i, i < 29 → owned ((pc+22).toBitVec+BitVec.ofNat 64 i)
  hsWrap : ∀ off : Nat, off ∈ [0,10,15,18,24] → (pc+22)+.ofNat off ≠ stop
  hSize : Mem.loadInt d.dmem (d.regs.r13.toBitVec+8#64) 8=some (size.toNat : Int)
  hPointer : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some (mapped.toNat : Int)
  hHeader : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
            Mem.loadInt d.dmem (d.regs.r13.toBitVec+i+16#64) 1=some ((byte i).toNat : Int)
  hPayload : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
            Mem.loadInt d.dmem (mapped.toBitVec+i) 1=some ((byte i).toNat : Int)
  hNativeOwned : ∀ i, i < 32 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 i)
  hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i)
  contexts : ∀ e : MachineData,
      ExternalMapResources owned d classPointer d.regs.r13 mapped size byte e →
      IOFinishInputs execute owned false fsBase d e caller
        classPointer d.regs.r13 mapped size byte stop (pc+51)

/-- The physical suffix resources instantiate the proved complete success path. -/
theorem ExternalVexInputs.complete
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64)
    (d : MachineData)
    (caller : MachineData)
    (classPointer : UInt64)
    (mapped : UInt64)
    (size : UInt64)
    (byte : BitVec 64 → UInt8)
    (pc : Int64)
    (stop : Int64)
    (inputs : ExternalVexInputs execute owned fsBase d caller classPointer mapped size byte pc stop)
    (hClass : d.regs.rbp=classPointer) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      31 ⟨d,pc⟩ := by
  exact external_vex_alloc_io_loaded execute owned fsBase inputs.available inputs.runtime d
    caller classPointer mapped size byte pc inputs.entry stop inputs.a inputs.b inputs.c inputs.z inputs.oldCallSlot
    inputs.hargs inputs.hcall inputs.hruntime inputs.hguard inputs.hcArgs
    inputs.hcCall inputs.hcGuard inputs.hGuardOwned inputs.hStackSeparate inputs.ht
    inputs.hsArgs inputs.hsCall inputs.hsEntry inputs.hsGuard inputs.hslot
    inputs.havailable inputs.halign inputs.hcontract inputs.hwrap inputs.hcWrap
    inputs.hWrapOwned inputs.hsWrap hClass inputs.hSize inputs.hPointer
    inputs.hHeader inputs.hPayload inputs.hNativeOwned inputs.hPayloadOwned inputs.contexts


/-- Concrete resources and runtime equations for the complete legacy success tail. -/
structure ExternalLegacyInputs
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64)
    (d : MachineData)
    (caller : MachineData)
    (classPointer : UInt64)
    (mapped : UInt64)
    (size : UInt64)
    (byte : BitVec 64 → UInt8)
    (pc : Int64)
    (stop : Int64) where
  available : MachineData → Prop
  runtime : MachineState → Effects
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCallSlot : Int
  hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩
  hcall : execute ⟨objectAllocArgsData true d,pc+5⟩=
            stepWith fetchF ⟨objectAllocArgsData true d,pc+5⟩
  hruntime : execute ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩=
            runtime ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩
  hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
            BytesAt e.dmem (pc+5+5).toBitVec (externalAllocGuardBytes true) →
            execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩
  hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes true)
  hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z]
  hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (externalAllocGuardBytes true)
  hGuardOwned : ∀ i, i < (externalAllocGuardBytes true).length →
            owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i)
  hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
            p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j
  ht : entry=pc+5+5+rel32Offset a b c z
  hsArgs : pc ≠ stop
  hsCall : pc+5 ≠ stop
  hsEntry : entry ≠ stop
  hsGuard : ∀ off : Nat, off ∈ [0,3,6] → (pc+5+5)+.ofNat off ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot
  havailable : available (nearCallData (objectAllocArgsData true d) (pc+5+5))
  halign : (nearCallData (objectAllocArgsData true d) (pc+5+5)).regs.rsp.toNat % 16=8
  hcontract : AllocAbiContract owned available entry runtime
  hwrap : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,6,11,21,24,28] →
            BytesAt e.dmem (pc+22).toBitVec externalLegacyWrapBytes →
            execute ⟨e,(pc+22)+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,(pc+22)+.ofNat off⟩
  hcWrap : BytesAt d.dmem (pc+22).toBitVec externalLegacyWrapBytes
  hWrapOwned : ∀ i, i < 32 → owned ((pc+22).toBitVec+BitVec.ofNat 64 i)
  hsWrap : ∀ off : Nat, off ∈ [0,6,11,21,24,28] → (pc+22)+.ofNat off ≠ stop
  hClassOwned : ∀ i, i < 8 → owned (d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
  hSize : Mem.loadInt d.dmem (d.regs.r13.toBitVec+8#64) 8=some (size.toNat : Int)
  hPointer : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some (mapped.toNat : Int)
  hHeader : ∀ i : BitVec 64, i.toNat < size.toNat → i.toNat < 16 →
            Mem.loadInt d.dmem (d.regs.r13.toBitVec+i+16#64) 1=some ((byte i).toNat : Int)
  hPayload : ∀ i : BitVec 64, i.toNat < size.toNat → 16 ≤ i.toNat →
            Mem.loadInt d.dmem (mapped.toBitVec+i) 1=some ((byte i).toNat : Int)
  hNativeOwned : ∀ i, i < 32 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 i)
  hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i)
  contexts : ∀ e : MachineData,
      ExternalMapResources owned d classPointer d.regs.r13 mapped size byte e →
      IOFinishInputs execute owned true fsBase d e caller
        classPointer d.regs.r13 mapped size byte stop (pc+54)

/-- The physical suffix resources instantiate the proved complete success path. -/
theorem ExternalLegacyInputs.complete
    (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64)
    (d : MachineData)
    (caller : MachineData)
    (classPointer : UInt64)
    (mapped : UInt64)
    (size : UInt64)
    (byte : BitVec 64 → UInt8)
    (pc : Int64)
    (stop : Int64)
    (inputs : ExternalLegacyInputs execute owned fsBase d caller classPointer mapped size byte pc stop)
    (hClass : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some (classPointer.toNat : Int)) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      32 ⟨d,pc⟩ := by
  exact external_legacy_alloc_io_loaded execute owned fsBase inputs.available inputs.runtime d
    caller classPointer mapped size byte pc inputs.entry stop inputs.a inputs.b inputs.c inputs.z inputs.oldCallSlot
    inputs.hargs inputs.hcall inputs.hruntime inputs.hguard inputs.hcArgs
    inputs.hcCall inputs.hcGuard inputs.hGuardOwned inputs.hStackSeparate inputs.ht
    inputs.hsArgs inputs.hsCall inputs.hsEntry inputs.hsGuard inputs.hslot
    inputs.havailable inputs.halign inputs.hcontract inputs.hwrap inputs.hcWrap
    inputs.hWrapOwned inputs.hsWrap hClass inputs.hClassOwned inputs.hSize
    inputs.hPointer inputs.hHeader inputs.hPayload inputs.hNativeOwned inputs.hPayloadOwned
    inputs.contexts


end Mochi.Machine.Mmap
