import MochiMmap.ExternalAllocInputs
import MochiMmap.ClassLoad

namespace Mochi.Machine.Mmap

/-- The first heartbeat retains the resources needed by the VEX allocation tail. -/
structure HeartbeatVexInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) where
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCall : Int
  live : MachineData → Prop
  available : MachineData → Prop
  runtime : MachineState → Effects
  code : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩
  runtimeCode : execute ⟨nearCallData d (pc+5),entry⟩=runtime ⟨nearCallData d (pc+5),entry⟩
  bytes : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z]
  target : entry=pc+5+rel32Offset a b c z
  callDistinct : pc ≠ stop
  entryDistinct : entry ≠ stop
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData d (pc+5))
  aligned : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8
  contract : HeartbeatContract owned live available entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  contexts : ∀ e, OpenLoopFrame owned d e → live e →
    ExternalVexInputs execute owned fsBase e caller classPointer mapped size byte (pc+5) stop

/-- Both heartbeat calls, external allocation/wrapping and IO return retain the
original selected memory and native mapping pointer. -/
theorem HeartbeatVexInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : HeartbeatVexInputs execute owned fsBase d caller classPointer mapped size byte pc stop)
    (hClass : d.regs.rbp=classPointer) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      33 ⟨d,pc⟩ := by
  apply heartbeat_call_loaded execute owned inputs.live inputs.available inputs.runtime d pc
    inputs.entry stop inputs.a inputs.b inputs.c inputs.z inputs.oldCall 31 _
    inputs.code inputs.runtimeCode inputs.bytes inputs.target inputs.callDistinct inputs.entryDistinct
    inputs.slot inputs.ready inputs.aligned inputs.contract
  intro t hpc hreturned hlive
  have hf := ByteReturn.nearLoopFrame owned d (pc+5) _ t hreturned inputs.separate
  rcases t with ⟨e,nextPC⟩
  change nextPC=pc+5 at hpc
  subst nextPC
  have hTail := (inputs.contexts e hf hlive).complete execute owned fsBase e caller
    classPointer mapped size byte (pc+5) stop (hf.path.trans hClass)
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨object,hObject⟩ := hfinal
  refine ⟨object,?_⟩
  have hr13 : e.regs.r13=d.regs.r13 := hf.r13
  simpa only [hr13] using hObject.memory_frame hf.memory

/-- The actual class load and both heartbeat/allocation stages finish the
successful VEX path in thirty-four C/runtime steps. -/
theorem class_vex_io_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc slot stop : Int64)
    (a b c z : UInt8)
    (hcode : execute ⟨d,pc⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec (classScalarLoadBytes a b c z))
    (ht : slot=pc+7+rel32Offset a b c z) (hs : pc ≠ stop)
    (hslot : Mem.loadInt d.dmem slot.toBitVec 8=some (classPointer.toNat : Int))
    (inputs : HeartbeatVexInputs execute owned fsBase
      {d with regs := {d.regs with rbp := classPointer}} caller
      classPointer mapped size byte (pc+7) stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      34 ⟨d,pc⟩ := by
  apply class_scalar_load_loaded execute fsBase d pc slot stop a b c z classPointer 33 _
    hcode hc ht hs hslot
  exact inputs.complete execute owned fsBase
    {d with regs := {d.regs with rbp := classPointer}} caller
    classPointer mapped size byte (pc+7) stop rfl


/-- The linked global load and retained first-heartbeat resources. -/
structure ClassVexInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) where
  slot : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  code : execute ⟨d,pc⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨d,pc⟩
  bytes : BytesAt d.dmem pc.toBitVec (classScalarLoadBytes a b c z)
  target : slot=pc+7+rel32Offset a b c z
  distinct : pc ≠ stop
  globalWord : Mem.loadInt d.dmem slot.toBitVec 8=some (classPointer.toNat : Int)
  heartbeat : HeartbeatVexInputs execute owned fsBase
    {d with regs := {d.regs with rbp := classPointer}} caller
    classPointer mapped size byte (pc+7) stop

theorem ClassVexInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : ClassVexInputs execute owned fsBase d caller classPointer mapped size byte pc stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      34 ⟨d,pc⟩ := by
  exact class_vex_io_loaded execute owned fsBase d caller classPointer mapped size byte
    pc inputs.slot stop inputs.a inputs.b inputs.c inputs.z inputs.code inputs.bytes
    inputs.target inputs.distinct inputs.globalWord inputs.heartbeat

/-- The first heartbeat retains the resources needed by the legacy allocation tail. -/
structure HeartbeatLegacyInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) where
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCall : Int
  live : MachineData → Prop
  available : MachineData → Prop
  runtime : MachineState → Effects
  code : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩
  runtimeCode : execute ⟨nearCallData d (pc+5),entry⟩=runtime ⟨nearCallData d (pc+5),entry⟩
  bytes : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z]
  target : entry=pc+5+rel32Offset a b c z
  callDistinct : pc ≠ stop
  entryDistinct : entry ≠ stop
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData d (pc+5))
  aligned : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8
  contract : HeartbeatContract owned live available entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  classOwned : ∀ i, i < 8 → owned (d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
  contexts : ∀ e, OpenLoopFrame owned d e → live e →
    ExternalLegacyInputs execute owned fsBase e caller classPointer mapped size byte (pc+5) stop

/-- Both heartbeat calls, external allocation/wrapping and IO return retain the
original selected memory and native mapping pointer. -/
theorem HeartbeatLegacyInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : HeartbeatLegacyInputs execute owned fsBase d caller classPointer mapped size byte pc stop)
    (hClass : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some (classPointer.toNat : Int)) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      34 ⟨d,pc⟩ := by
  apply heartbeat_call_loaded execute owned inputs.live inputs.available inputs.runtime d pc
    inputs.entry stop inputs.a inputs.b inputs.c inputs.z inputs.oldCall 32 _
    inputs.code inputs.runtimeCode inputs.bytes inputs.target inputs.callDistinct inputs.entryDistinct
    inputs.slot inputs.ready inputs.aligned inputs.contract
  intro t hpc hreturned hlive
  have hf := ByteReturn.nearLoopFrame owned d (pc+5) _ t hreturned inputs.separate
  rcases t with ⟨e,nextPC⟩
  change nextPC=pc+5 at hpc
  subst nextPC
  have hClassNew : Mem.loadInt e.dmem (e.regs.rsp.toBitVec+8#64) 8=some (classPointer.toNat : Int) := by
    have hsp : e.regs.rsp=d.regs.rsp := hf.stack
    rw [hsp]
    exact (loadInt_frame _ 8 hf.memory inputs.classOwned).trans hClass
  have hTail := (inputs.contexts e hf hlive).complete execute owned fsBase e caller
    classPointer mapped size byte (pc+5) stop hClassNew
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨object,hObject⟩ := hfinal
  refine ⟨object,?_⟩
  have hr13 : e.regs.r13=d.regs.r13 := hf.r13
  simpa only [hr13] using hObject.memory_frame hf.memory


/-- The legacy prefix grows selected ownership after its actual class spill,
then executes both heartbeats and complete successful caller return. -/
theorem class_legacy_io_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc slot stop : Int64)
    (a b c z : UInt8) (oldWord : Int)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,8] →
      execute ⟨e,pc+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (classVectorPrefixBytes a b c z))
    (ht : slot=pc+8+rel32Offset a b c z)
    (hs : ∀ off : Nat, off ∈ [0,8] → pc+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem slot.toBitVec 8=some (classPointer.toNat : Int))
    (hword : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some oldWord)
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
    (inputs : HeartbeatLegacyInputs execute
      (fun p => owned p ∨ ∃ i, i < 8 ∧ p=d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
      fsBase (classVectorPrefixData d classPointer) caller
      classPointer mapped size byte (pc+14) stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      36 ⟨d,pc⟩ := by
  apply class_vector_prefix_loaded execute (fetchG fsBase) owned d pc slot stop a b c z
    classPointer oldWord 34 _ hcode hc ht hs hslot hword hSeparate
  intro hFrame hClass
  have hTail := inputs.complete execute _ fsBase (classVectorPrefixData d classPointer) caller
    classPointer mapped size byte (pc+14) stop hClass
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨object,hObject⟩ := hfinal
  have hSmall : MappedIOObjectReturn owned (classVectorPrefixData d classPointer).dmem
      caller object classPointer d.regs.r13 mapped size byte final := by
    exact ⟨hObject.io.mono (fun p hp => Or.inl hp),hObject.objectNonnull,
      hObject.objectHeader,hObject.objectClass,hObject.mapping⟩
  exact ⟨object,hSmall.memory_frame hFrame⟩


/-- The linked legacy global load, spill and retained first-heartbeat resources. -/
structure ClassLegacyInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) where
  slot : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldWord : Int
  code : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,8] →
    execute ⟨e,pc+.ofNat off⟩=stepConstructorStoreUsing (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  bytes : BytesAt d.dmem pc.toBitVec (classVectorPrefixBytes a b c z)
  target : slot=pc+8+rel32Offset a b c z
  distinct : ∀ off : Nat, off ∈ [0,8] → pc+.ofNat off ≠ stop
  globalWord : Mem.loadInt d.dmem slot.toBitVec 8=some (classPointer.toNat : Int)
  stackWord : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some oldWord
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i
  heartbeat : HeartbeatLegacyInputs execute
    (fun p => owned p ∨ ∃ i, i < 8 ∧ p=d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
    fsBase (classVectorPrefixData d classPointer) caller
    classPointer mapped size byte (pc+14) stop

theorem ClassLegacyInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : ClassLegacyInputs execute owned fsBase d caller classPointer mapped size byte pc stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      36 ⟨d,pc⟩ := by
  exact class_legacy_io_loaded execute owned fsBase d caller classPointer mapped size byte
    pc inputs.slot stop inputs.a inputs.b inputs.c inputs.z inputs.oldWord inputs.code inputs.bytes
    inputs.target inputs.distinct inputs.globalWord inputs.stackWord inputs.separate inputs.heartbeat


end Mochi.Machine.Mmap
