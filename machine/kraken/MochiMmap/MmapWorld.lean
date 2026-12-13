import MochiMmap.MmapPath
import MochiMmap.World
import MochiMmap.CodeBoundary

namespace Mochi.Machine.Mmap

/-- The two result instructions precede either actual successor boundary. -/
theorem mmap_result_outside (large failed : Bool) (pc : Int64) (off : Nat)
    (ho : off ∈ [0,4]) :
    pc+Int64.ofNat off ≠ if failed then mmapResultTarget large pc else pc+10 := by
  cases failed with
  | false =>
    simpa only [Bool.false_eq_true,↓reduceIte,show (Int64.ofNat 10 : Int64)=10 by rfl] using
      code_offset_ne pc off 10 (by simp at ho; omega) (by decide)
  | true =>
    cases large with
    | false =>
      simpa only [mmapResultTarget,Bool.false_eq_true,↓reduceIte] using
        code_offset_ne pc off 399 (by simp at ho; omega) (by decide)
    | true =>
      simpa only [mmapResultTarget,↓reduceIte] using
        code_offset_ne pc off 405 (by simp at ho; omega) (by decide)

/-- The fetched comparison and branch terminate at their exact outcome boundary. -/
theorem mmap_result_complete (execute : MachineState → Effects) (large : Bool)
    (fsBase : BitVec 64) (d : MachineData) (pc : Int64)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec (mmapResultBytes large) →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mmapResultBytes large)) :
    runsWith execute
      (if d.regs.rax.toBitVec == 0xffffffffffffffff#64 then mmapResultTarget large pc else pc+10)
      (fun t => ∃ status : StatusFlags, t.data={d with status := status} ∧
        status.zf=(d.regs.rax.toBitVec == 0xffffffffffffffff#64)) 2 ⟨d,pc⟩ := by
  apply mmap_result_loaded execute large fsBase d pc _ 0 _ hcode hc
    (fun off ho => mmap_result_outside large _ pc off ho)
  intro status hz
  simp only [runsWith,↓reduceIte]
  exact ⟨status,rfl,hz⟩

/-- Both mmap outcomes preserve the exact external state and returned registers. -/
theorem mmap_result_world {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (world : World)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec (mmapResultBytes large) →
      optionalCpuEngine cpuStep ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec (mmapResultBytes large)) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=(if d.regs.rax.toBitVec == 0xffffffffffffffff#64
          then mmapResultTarget large pc else pc+10) ∧
        (∃ status : StatusFlags, t.cpu.data={d with status := status} ∧
          status.zf=(d.regs.rax.toBitVec == 0xffffffffffffffff#64)) ∧ t.world=world)
      ⟨⟨d,pc⟩,world⟩ := by
  exact runsWith_optional_world cpuStep external _ _ 2 ⟨d,pc⟩ world
    (mmap_result_complete (optionalCpuEngine cpuStep) large fsBase d pc hcode hc)


/-- The actual mmap CALL and complete Linux effects preserve the external world. -/
theorem mmap_call_world {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (errnoAddress : UInt64) (bytes : ByteArray) (fd : UInt32) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry : Int64) (a b c z : UInt8) (oldCall : Int)
    (hcode : optionalCpuEngine cpuStep ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩)
    (hruntime : optionalCpuEngine cpuStep ⟨nearCallData d (pc+5),entry⟩=
      runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry=pc+5+rel32Offset a b c z) (hentry : entry ≠ pc+5)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8)
    (haddress : d.regs.rdi=0) (hsize : d.regs.rsi.toNat=bytes.size)
    (hprot : d.regs.rdx=1) (hflags : d.regs.rcx=1)
    (hfd : d.regs.r8.toUInt32=fd) (hoffset : d.regs.r9=0)
    (hcontract : LibcMmapContract owned available live errnoAddress bytes fd entry runtime) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=pc+5 ∧
        LibcMmapReturn owned live errnoAddress bytes (nearCallData d (pc+5)) t.cpu ∧
        t.world=world) ⟨⟨d,pc⟩,world⟩ := by
  apply runsWith_optional_world cpuStep external (pc+5)
    (LibcMmapReturn owned live errnoAddress bytes (nearCallData d (pc+5))) 2 ⟨d,pc⟩ world
  apply mmap_call_loaded (optionalCpuEngine cpuStep) owned available live errnoAddress bytes fd
    runtime d pc entry (pc+5) a b c z oldCall 0 _ hcode hruntime hc ht
    (by simpa only [Int64.add_zero,show (Int64.ofNat 0 : Int64)=0 by rfl,
      show (Int64.ofNat 5 : Int64)=5 by rfl] using code_offset_ne pc 0 5 (by decide) (by decide))
    hentry hslot havailable halign haddress hsize hprot hflags hfd hoffset hcontract
  intro t hpc hreturn
  simpa only [runsWith,hpc,↓reduceIte] using hreturn


/-- Complete native mmap effects and actual result classification retain the
precise success or errno outcome and the unchanged external state. -/
theorem mmap_call_classify_world {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (errnoAddress : UInt64) (bytes : ByteArray) (fd : UInt32) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry : Int64) (a b c z : UInt8) (oldCall : Int)
    (large : Bool) (fsBase : BitVec 64)
    (hcode : optionalCpuEngine cpuStep ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩)
    (hruntime : optionalCpuEngine cpuStep ⟨nearCallData d (pc+5),entry⟩=
      runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry=pc+5+rel32Offset a b c z) (hentry : entry ≠ pc+5)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8)
    (haddress : d.regs.rdi=0) (hsize : d.regs.rsi.toNat=bytes.size)
    (hprot : d.regs.rdx=1) (hflags : d.regs.rcx=1)
    (hfd : d.regs.r8.toUInt32=fd) (hoffset : d.regs.r9=0)
    (hcontract : LibcMmapContract owned available live errnoAddress bytes fd entry runtime)
    (hResultCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem (pc+5).toBitVec (mmapResultBytes large) →
      optionalCpuEngine cpuStep ⟨e,(pc+5)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,(pc+5)+.ofNat off⟩)
    (hcResult : BytesAt d.dmem (pc+5).toBitVec (mmapResultBytes large))
    (hResultOwned : ∀ i, i < 10 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hLiveFrame : ∀ before after : MachineData, after.dmem=before.dmem →
      after.regs.rsp=before.regs.rsp → live before → live after) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=(if t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64
          then mmapResultTarget large (pc+5) else pc+15) ∧
        LibcMmapReturn owned live errnoAddress bytes (nearCallData d (pc+5)) t.cpu ∧
        t.cpu.data.status.zf=(t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64) ∧
        t.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hCall := mmap_call_world cpuStep external world owned available live errnoAddress bytes fd
    runtime d pc entry a b c z oldCall hcode hruntime hc ht hentry hslot havailable halign
    haddress hsize hprot hflags hfd hoffset hcontract
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hCall ?_
  intro s hs
  rcases s with ⟨⟨r,returnPC⟩,w⟩
  rcases hs with ⟨hpc,hReturn,hworld⟩
  dsimp only at hpc hReturn hworld
  subst returnPC
  subst w
  have hCallFrame := nearCallData_memory owned d (pc+5) hSeparate
  have hFrame : ∀ p, owned p → r.dmem.get? p=d.dmem.get? p := by
    intro p hp
    exact (hReturn.frame.memory p hp).trans (hCallFrame p hp)
  have hcNew : BytesAt r.dmem (pc+5).toBitVec (mmapResultBytes large) :=
    bytesAt_frame hFrame (fun i hi => hResultOwned i (by simpa [mmapResultBytes] using hi)) hcResult
  have hResult := mmap_result_world cpuStep external large fsBase r (pc+5) world hResultCode hcNew
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hResult
  intro t ht
  rcases t with ⟨⟨e,nextPC⟩,w⟩
  rcases ht with ⟨hpc,⟨status,hData,hzf⟩,hworld⟩
  dsimp only at hpc hData hworld
  subst e
  subst w
  have hAfter : LibcMmapReturn owned live errnoAddress bytes (nearCallData d (pc+5))
      ⟨{r with status := status},nextPC⟩ := by
    refine ⟨?_,hLiveFrame r _ rfl rfl hReturn.live,hReturn.outcome⟩
    exact ⟨rfl,hReturn.frame.memory,hReturn.frame.stack,hReturn.frame.rbx,hReturn.frame.rbp,
      hReturn.frame.r12,hReturn.frame.r13,hReturn.frame.r14,hReturn.frame.r15⟩
  refine ⟨?_,hAfter,hzf,rfl⟩
  simpa only [Int64.add_assoc,show (5+10 : Int64)=15 by decide] using hpc


/-- The six real ABI argument moves reach their actual CALL boundary. -/
theorem mmap_args_complete (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc : Int64)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,5,8,13,18] →
      BytesAt e.dmem pc.toBitVec mmapArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mmapArgsBytes) :
    runsWith execute (pc+21) (fun t => ∃ af, t.data=mmapArgsData d af) 6 ⟨d,pc⟩ := by
  apply mmap_args_loaded execute fsBase d pc (pc+21) 0 _ hcode hc
    (fun off ho => by
      simpa only [show (Int64.ofNat 21 : Int64)=21 by rfl] using
        code_offset_ne pc off 21 (by simp at ho; omega) (by decide))
  intro af
  simp only [runsWith,↓reduceIte]
  exact ⟨af,rfl⟩

/-- Argument preparation retains the complete external state. -/
theorem mmap_args_world {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (fsBase : BitVec 64) (d : MachineData) (pc : Int64) (world : World)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,5,8,13,18] →
      BytesAt e.dmem pc.toBitVec mmapArgsBytes →
      optionalCpuEngine cpuStep ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec mmapArgsBytes) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => t.cpu.pc=pc+21 ∧ (∃ af, t.cpu.data=mmapArgsData d af) ∧ t.world=world)
      ⟨⟨d,pc⟩,world⟩ := by
  exact runsWith_optional_world cpuStep external (pc+21) _ 6 ⟨d,pc⟩ world
    (mmap_args_complete (optionalCpuEngine cpuStep) fsBase d pc hcode hc)


/-- The six actual arguments, CALL, Linux effects and result branch reach their
exact outcome boundary over the unchanged external world. -/
theorem mmap_prepared_classify_world {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop) (world : World)
    (owned : BitVec 64 → Prop)
    (available live : MachineData → Prop)
    (errnoAddress : UInt64)
    (bytes : ByteArray)
    (fd : UInt32)
    (runtime : MachineState → Effects)
    (large : Bool)
    (fsBase : BitVec 64)
    (d : MachineData)
    (pc entry : Int64)
    (a b c z : UInt8)
    (oldCall : Int)
    (hcodeArgs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,5,8,13,18] →
      BytesAt e.dmem pc.toBitVec mmapArgsBytes →
      (optionalCpuEngine cpuStep) ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hcodeCall : ∀ e : MachineData, BytesAt e.dmem (pc+21).toBitVec [0xe8,a,b,c,z] →
      (optionalCpuEngine cpuStep) ⟨e,pc+21⟩ = stepWith fetchF ⟨e,pc+21⟩)
    (hruntime : ∀ e : MachineData, (optionalCpuEngine cpuStep) ⟨e,entry⟩ = runtime ⟨e,entry⟩)
    (hcodeResult : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem (pc+26).toBitVec (mmapResultBytes large) →
      (optionalCpuEngine cpuStep) ⟨e,(pc+26)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+26)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec mmapArgsBytes)
    (hcCall : BytesAt d.dmem (pc+21).toBitVec [0xe8,a,b,c,z])
    (hcResult : BytesAt d.dmem (pc+26).toBitVec (mmapResultBytes large))
    (ht : entry = pc+26+rel32Offset a b c z)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hResultOwned : ∀ i, i < 10 → owned ((pc+26).toBitVec+BitVec.ofNat 64 i))
    (havailable : ∀ af : Bool, available (nearCallData (mmapArgsData d af) (pc+26)))
    (halign : (nearCallData d (pc+26)).regs.rsp.toNat % 16 = 8)
    (hsize : d.regs.r12.toNat = bytes.size)
    (hfd : d.regs.rbx.toUInt32 = fd)
    (hcontract : LibcMmapContract owned available live errnoAddress bytes fd entry runtime)
    (hLiveFrame : ∀ e newer : MachineData, newer.dmem = e.dmem →
      newer.regs.rsp = e.regs.rsp → live e → live newer)
    (hReturnDistinct : entry ≠ pc+26) :
    Eventually (worldWithCpu cpuStep external)
      (fun t => ∃ af : Bool,
        t.cpu.pc=(if t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64
          then mmapResultTarget large (pc+26) else pc+36) ∧
        LibcMmapReturn owned live errnoAddress bytes
          (nearCallData (mmapArgsData d af) (pc+26)) t.cpu ∧
        t.cpu.data.status.zf=(t.cpu.data.regs.rax.toBitVec == 0xffffffffffffffff#64) ∧
        t.world=world) ⟨⟨d,pc⟩,world⟩ := by
  have hArgs := mmap_args_world cpuStep external fsBase d pc world hcodeArgs hcArgs
  refine eventually_trans (worldWithCpu cpuStep external) _ _ _ hArgs ?_
  intro s hs
  rcases s with ⟨⟨e,callPC⟩,w⟩
  rcases hs with ⟨hpc,⟨af,hData⟩,hworld⟩
  dsimp only at hpc hData hworld
  subst callPC
  subst e
  subst w
  have hfdPrepared : (mmapArgsData d af).regs.r8.toUInt32=fd := by
    change UInt32.ofBitVec (((d.regs.rbx.toBitVec.take 32).zeroExtend 64).take 32)=fd
    rw [BitVec.take_zeroExtend_32]
    exact hfd
  have htNew : entry=(pc+21)+5+rel32Offset a b c z := by
    simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using ht
  have hReturnNew : entry ≠ (pc+21)+5 := by
    simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using hReturnDistinct
  have hResultCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem ((pc+21)+5).toBitVec (mmapResultBytes large) →
      optionalCpuEngine cpuStep ⟨e,((pc+21)+5)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,((pc+21)+5)+.ofNat off⟩ := by
    simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using hcodeResult
  have hcResultNew : BytesAt (mmapArgsData d af).dmem ((pc+21)+5).toBitVec
      (mmapResultBytes large) := by
    simpa only [mmapArgsData,Int64.add_assoc,show (21+5 : Int64)=26 by decide] using hcResult
  have hOwnedNew : ∀ i, i < 10 → owned (((pc+21)+5).toBitVec+BitVec.ofNat 64 i) := by
    simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using hResultOwned
  have hAvailableNew : available (nearCallData (mmapArgsData d af) ((pc+21)+5)) := by
    simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using havailable af
  have hCall := mmap_call_classify_world cpuStep external world owned available live
    errnoAddress bytes fd runtime (mmapArgsData d af) (pc+21) entry a b c z oldCall large fsBase
    (hcodeCall (mmapArgsData d af) hcCall)
    (hruntime (nearCallData (mmapArgsData d af) ((pc+21)+5))) hcCall htNew hReturnNew hslot
    hAvailableNew halign rfl hsize rfl rfl hfdPrepared rfl hcontract
    hResultCode hcResultNew hOwnedNew hseparate hLiveFrame
  apply eventually_weaken (worldWithCpu cpuStep external) _ _ _ ?_ hCall
  intro t ht
  refine ⟨af,?_⟩
  simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide,
    show (21+15 : Int64)=36 by decide] using ht

end Mochi.Machine.Mmap
