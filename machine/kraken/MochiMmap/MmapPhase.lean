import MochiMmap.ErrorCleanupIO
import MochiMmap.MmapWorld
import MochiMmap.MapHeaderIOSuccess

set_option maxRecDepth 4096

namespace Mochi.Machine.Mmap

/-- All actual mmap arguments retain the original selected caller resources. -/
theorem LibcMmapReturn.args_frame (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (errnoAddress : UInt64) (bytes : ByteArray) (d : MachineData) (ret : Int64) (af : Bool)
    (t : MachineState)
    (h : LibcMmapReturn owned live errnoAddress bytes (nearCallData (mmapArgsData d af) ret) t)
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    OpenLoopFrame owned d t.data := by
  have hf := ByteReturn.nearLoopFrame owned (mmapArgsData d af) ret _ t h.frame hSeparate
  exact ⟨hf.memory,hf.stack,hf.path,hf.r12,hf.r13,hf.r14,hf.r15⟩

/-- The returned IO object carries a saved mapping or its represented Linux error. -/
def MmapPhaseResult (owned : BitVec 64 → Prop) (before : DataMem) (caller : MachineData)
    (classPointer map size : UInt64) (bytes : ByteArray)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (final : MachineState) : Prop :=
  (∃ object payload, MappedIOObjectReturn owned before caller object classPointer map payload size
    (fun i => bytes[i.toNat]?.getD 0) final) ∨
  (∃ value number, 0 < number.toNat ∧ number.toNat < 2^31 ∧
    IOObjectReturn owned before caller true value final ∧ rep final.data.dmem value number path)

/-- Existing code and native ABI resources for both actual mmap outcomes. -/
structure MmapWorldInputs
    (cpuStep : MachineState → Option Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32)
    where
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
  hcodeArgs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,5,8,13,18] →
      BytesAt e.dmem pc.toBitVec mmapArgsBytes →
      (optionalCpuEngine cpuStep) ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  hcodeCall : ∀ e : MachineData, BytesAt e.dmem (pc+21).toBitVec [0xe8,a,b,c,z] →
      (optionalCpuEngine cpuStep) ⟨e,pc+21⟩ = stepWith fetchF ⟨e,pc+21⟩
  hruntime : ∀ e : MachineData, (optionalCpuEngine cpuStep) ⟨e,entry⟩ = runtime ⟨e,entry⟩
  hcodeResult : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem (pc+26).toBitVec (mmapResultBytes large) →
      (optionalCpuEngine cpuStep) ⟨e,(pc+26)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+26)+.ofNat off⟩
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

theorem MmapWorldInputs.classify {World : Type}
    (cpuStep : MachineState → Option Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (bytes : ByteArray) (fd : UInt32)
    (inputs : MmapWorldInputs cpuStep owned large fsBase d pc bytes fd)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => ∃ af : Bool,
        t.cpu.pc=(if t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64
          then mmapResultTarget large (pc+26) else pc+36) ∧
        LibcMmapReturn owned inputs.live inputs.errnoAddress bytes
          (nearCallData (mmapArgsData d af) (pc+26)) t.cpu ∧
        t.cpu.data.status.zf=(t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64) ∧
        t.world=world) ⟨⟨d,pc⟩,world⟩ := by
  exact mmap_prepared_classify_world
    cpuStep external world owned
    inputs.available inputs.live inputs.errnoAddress bytes
    fd inputs.runtime large fsBase
    d pc inputs.entry inputs.a
    inputs.b inputs.c inputs.z inputs.oldCall
    inputs.hcodeArgs inputs.hcodeCall inputs.hruntime inputs.hcodeResult
    inputs.hcArgs inputs.hcCall inputs.hcResult inputs.ht
    inputs.hslot inputs.hseparate inputs.hResultOwned inputs.havailable
    inputs.halign inputs.hsize inputs.hfd inputs.hcontract
    inputs.hLiveFrame inputs.hReturnDistinct

/-- Physical continuations handle every Linux mmap result through caller return. -/
structure MmapVexPhaseInputs
    (cpuStep : MachineState → Option Effects) (owned mapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (bytes : ByteArray) (fd : UInt32)
    (classPointer : UInt64) (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  call : MmapWorldInputs cpuStep mapOwned false fsBase d pc bytes fd
  callerInclude : ∀ p, owned p → mapOwned p
  success : ∀ af t, t.pc=pc+36 →
    LibcMmapReturn mapOwned call.live call.errnoAddress bytes (nearCallData (mmapArgsData d af) (pc+26)) t →
    t.data.regs.rax.toBitVec ≠ 0xffffffffffffffff#64 →
    HeaderPrepareVexInputs (optionalCpuEngine cpuStep) owned fsBase t.data caller classPointer
      t.data.regs.rax d.regs.r12 (fun i => bytes[i]?.getD 0) (pc+36) stop
  failure : ∀ af t (number : UInt32), t.pc=mmapResultTarget false (pc+26) →
    LibcMmapReturn mapOwned call.live call.errnoAddress bytes (nearCallData (mmapArgsData d af) (pc+26)) t →
    t.data.regs.rax.toBitVec=0xffffffffffffffff#64 →
    0 < number.toNat → number.toNat < 2^31 →
    Mem.loadInt t.data.dmem call.errnoAddress.toBitVec 4=some (number.toNat : Int) →
    MmapCleanupErrorIOInputs (optionalCpuEngine cpuStep) owned false fsBase t.data caller
      (mmapResultTarget false (pc+26)) stop rep fd number path

/-- Every mmap outcome returns its precise mapping or represented error while
retaining the external state and original selected caller frame. -/
theorem MmapVexPhaseInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned mapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (bytes : ByteArray) (fd : UInt32)
    (classPointer : UInt64) (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : MmapVexPhaseInputs cpuStep owned mapOwned fsBase d caller pc stop bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 d.regs.r12 bytes rep path final.cpu ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := inputs.call.classify cpuStep mapOwned false fsBase d pc bytes fd external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨af,hpc,hReturn,hzf,hworld⟩
  dsimp only at hpc hReturn hzf hworld
  subst w
  have hfMap := hReturn.args_frame mapOwned inputs.call.live inputs.call.errnoAddress bytes d (pc+26)
    af ⟨e,nextPC⟩ inputs.call.hseparate
  have hf := hfMap.mono inputs.callerInclude
  rcases hReturn.outcome with ⟨hFailed,number,hPositive,hSigned,hErrno⟩ | ⟨hSuccess,hRead,hApart⟩
  · have hNext : nextPC=mmapResultTarget false (pc+26) := by
      change e.regs.rax.toBitVec = 0xffffffffffffffff#64 at hFailed
      rw [hFailed] at hpc
      simpa only [beq_self_eq_true,ite_true] using hpc
    subst nextPC
    have hTail := (inputs.failure af _ number rfl hReturn hFailed hPositive hSigned hErrno).complete
      (optionalCpuEngine cpuStep) owned false fsBase e caller
      (mmapResultTarget false (pc+26)) stop rep fd number path
    have hWorldTail := runsWith_optional_world cpuStep external stop _ 34
      ⟨e,mmapResultTarget false (pc+26)⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorldTail
    intro final hfinal
    rcases hfinal with ⟨hpc,⟨value,hIO,hRep⟩,hw⟩
    exact ⟨hpc,Or.inr ⟨value,number,hPositive,hSigned,hIO.memory_frame hf.memory,hRep⟩,hw⟩
  · change e.regs.rax.toBitVec ≠ 0xffffffffffffffff#64 at hSuccess
    have hFalse : (e.regs.rax.toBitVec == 0xffffffffffffffff#64)=false := by simp [hSuccess]
    have hNext : nextPC=pc+36 := by simpa only [hFalse,Bool.false_eq_true,ite_false] using hpc
    subst nextPC
    have hTail := (inputs.success af _ rfl hReturn hSuccess).complete (optionalCpuEngine cpuStep)
      owned fsBase e caller classPointer e.regs.rax d.regs.r12 (fun i => bytes[i]?.getD 0) (pc+36) stop
    have hWorldTail := runsWith_optional_world cpuStep external stop _ 62 ⟨e,pc+36⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorldTail
    intro final hfinal
    rcases hfinal with ⟨hpc,⟨object,hObject⟩,hw⟩
    have hMap : e.regs.r13=d.regs.r13 := hf.r13
    refine ⟨hpc,Or.inl ⟨object,e.regs.rax,?_⟩,hw⟩
    simpa only [hMap] using hObject.memory_frame hf.memory

/-- Physical continuations handle every Linux mmap result through caller return. -/
structure MmapLegacyPhaseInputs
    (cpuStep : MachineState → Option Effects) (owned mapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (bytes : ByteArray) (fd : UInt32)
    (classPointer : UInt64) (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  call : MmapWorldInputs cpuStep mapOwned true fsBase d pc bytes fd
  callerInclude : ∀ p, owned p → mapOwned p
  success : ∀ af t, t.pc=pc+36 →
    LibcMmapReturn mapOwned call.live call.errnoAddress bytes (nearCallData (mmapArgsData d af) (pc+26)) t →
    t.data.regs.rax.toBitVec ≠ 0xffffffffffffffff#64 →
    HeaderPrepareLegacyInputs (optionalCpuEngine cpuStep) owned fsBase t.data caller classPointer
      t.data.regs.rax d.regs.r12 (fun i => bytes[i]?.getD 0) (pc+36) stop
  failure : ∀ af t (number : UInt32), t.pc=mmapResultTarget true (pc+26) →
    LibcMmapReturn mapOwned call.live call.errnoAddress bytes (nearCallData (mmapArgsData d af) (pc+26)) t →
    t.data.regs.rax.toBitVec=0xffffffffffffffff#64 →
    0 < number.toNat → number.toNat < 2^31 →
    Mem.loadInt t.data.dmem call.errnoAddress.toBitVec 4=some (number.toNat : Int) →
    MmapCleanupErrorIOInputs (optionalCpuEngine cpuStep) owned true fsBase t.data caller
      (mmapResultTarget true (pc+26)) stop rep fd number path

/-- Every mmap outcome returns its precise mapping or represented error while
retaining the external state and original selected caller frame. -/
theorem MmapLegacyPhaseInputs.complete {World : Type}
    (cpuStep : MachineState → Option Effects) (owned mapOwned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64) (bytes : ByteArray) (fd : UInt32)
    (classPointer : UInt64) (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : MmapLegacyPhaseInputs cpuStep owned mapOwned fsBase d caller pc stop bytes fd classPointer rep path)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World) :
    Eventually (worldWithCpu cpuStep external)
      (fun final => final.cpu.pc=stop ∧
        MmapPhaseResult owned d.dmem caller classPointer d.regs.r13 d.regs.r12 bytes rep path final.cpu ∧
        final.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := inputs.call.classify cpuStep mapOwned true fsBase d pc bytes fd external world
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨e,nextPC⟩,w⟩
  rcases hs with ⟨af,hpc,hReturn,hzf,hworld⟩
  dsimp only at hpc hReturn hzf hworld
  subst w
  have hfMap := hReturn.args_frame mapOwned inputs.call.live inputs.call.errnoAddress bytes d (pc+26)
    af ⟨e,nextPC⟩ inputs.call.hseparate
  have hf := hfMap.mono inputs.callerInclude
  rcases hReturn.outcome with ⟨hFailed,number,hPositive,hSigned,hErrno⟩ | ⟨hSuccess,hRead,hApart⟩
  · have hNext : nextPC=mmapResultTarget true (pc+26) := by
      change e.regs.rax.toBitVec = 0xffffffffffffffff#64 at hFailed
      rw [hFailed] at hpc
      simpa only [beq_self_eq_true,ite_true] using hpc
    subst nextPC
    have hTail := (inputs.failure af _ number rfl hReturn hFailed hPositive hSigned hErrno).complete
      (optionalCpuEngine cpuStep) owned true fsBase e caller
      (mmapResultTarget true (pc+26)) stop rep fd number path
    have hWorldTail := runsWith_optional_world cpuStep external stop _ 34
      ⟨e,mmapResultTarget true (pc+26)⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorldTail
    intro final hfinal
    rcases hfinal with ⟨hpc,⟨value,hIO,hRep⟩,hw⟩
    exact ⟨hpc,Or.inr ⟨value,number,hPositive,hSigned,hIO.memory_frame hf.memory,hRep⟩,hw⟩
  · change e.regs.rax.toBitVec ≠ 0xffffffffffffffff#64 at hSuccess
    have hFalse : (e.regs.rax.toBitVec == 0xffffffffffffffff#64)=false := by simp [hSuccess]
    have hNext : nextPC=pc+36 := by simpa only [hFalse,Bool.false_eq_true,ite_false] using hpc
    subst nextPC
    have hTail := (inputs.success af _ rfl hReturn hSuccess).complete (optionalCpuEngine cpuStep)
      owned fsBase e caller classPointer e.regs.rax d.regs.r12 (fun i => bytes[i]?.getD 0) (pc+36) stop
    have hWorldTail := runsWith_optional_world cpuStep external stop _ 64 ⟨e,pc+36⟩ world hTail
    apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hWorldTail
    intro final hfinal
    rcases hfinal with ⟨hpc,⟨object,hObject⟩,hw⟩
    have hMap : e.regs.r13=d.regs.r13 := hf.r13
    refine ⟨hpc,Or.inl ⟨object,e.regs.rax,?_⟩,hw⟩
    simpa only [hMap] using hObject.memory_frame hf.memory

end Mochi.Machine.Mmap
