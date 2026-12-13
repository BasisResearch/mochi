import MochiMmap.MmapRuntime
import MochiMmap.MmapCode
import MochiMmap.Stack

namespace Mochi.Machine.Mmap

/-- The actual mmap CALL, complete supplied Linux effects and fetched
MAP_FAILED decision retain the precise mapping or errno outcome. -/
theorem mmap_path_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (errnoAddress : UInt64) (bytes : ByteArray) (fd : UInt32) (runtime : MachineState → Effects)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcodeCall : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩ = runtime ⟨nearCallData d (pc+5),entry⟩)
    (hcodeResult : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem (pc+5).toBitVec (mmapResultBytes large) →
      execute ⟨e,(pc+5)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+5)+.ofNat off⟩)
    (hcCall : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (hcResult : BytesAt d.dmem (pc+5).toBitVec (mmapResultBytes large))
    (ht : entry = pc+5+rel32Offset a b c z) (hsCall : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hsResult : ∀ off : Nat, off ∈ [0,4] → (pc+5)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hResultOwned : ∀ i, i < 10 → owned ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (haddress : d.regs.rdi = 0) (hsize : d.regs.rsi.toNat = bytes.size)
    (hprot : d.regs.rdx = 1) (hflags : d.regs.rcx = 1)
    (hfd : d.regs.r8.toUInt32 = fd) (hoffset : d.regs.r9 = 0)
    (hcontract : LibcMmapContract owned available live errnoAddress bytes fd entry runtime)
    (hLiveFrame : ∀ e newer : MachineData, newer.dmem = e.dmem →
      newer.regs.rsp = e.regs.rsp → live e → live newer)
    (cont : ∀ t : MachineState,
      t.pc = (if t.data.regs.rax.toBitVec == 0xffffffffffffffff#64
        then mmapResultTarget large (pc+5) else pc+15) →
      LibcMmapReturn owned live errnoAddress bytes (nearCallData d (pc+5)) t →
      t.data.status.zf = (t.data.regs.rax.toBitVec == 0xffffffffffffffff#64) →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+4) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+2)+2) ⟨d,pc⟩
  refine mmap_call_loaded execute owned available live errnoAddress bytes fd runtime
    d pc entry stop a b c z oldCall (fuel+2) post hcodeCall hruntime hcCall ht
    hsCall hsEntry hslot havailable halign haddress hsize hprot hflags hfd hoffset hcontract ?_
  intro t hpc hreturn
  have hcallFrame := nearCallData_memory owned d (pc+5) hseparate
  have hframe (p : BitVec 64) (hp : owned p) : t.data.dmem.get? p = d.dmem.get? p :=
    (hreturn.frame.memory p hp).trans (hcallFrame p hp)
  have hcResultNew : BytesAt t.data.dmem (pc+5).toBitVec (mmapResultBytes large) :=
    bytesAt_frame hframe (fun i hi => hResultOwned i (by simpa [mmapResultBytes] using hi)) hcResult
  rcases t with ⟨r,returnPC⟩
  change returnPC = pc+5 at hpc
  subst returnPC
  refine mmap_result_loaded execute large fsBase r (pc+5) stop fuel post
    hcodeResult hcResultNew hsResult ?_
  intro status hz
  let after := { r with status := status }
  let next := if r.regs.rax.toBitVec == 0xffffffffffffffff#64
    then mmapResultTarget large (pc+5) else (pc+5)+10
  have hafter : LibcMmapReturn owned live errnoAddress bytes (nearCallData d (pc+5)) ⟨after,next⟩ := by
    refine ⟨?_,hLiveFrame r after rfl rfl hreturn.live,hreturn.outcome⟩
    exact ⟨rfl,hreturn.frame.memory,hreturn.frame.stack,hreturn.frame.rbx,hreturn.frame.rbp,
      hreturn.frame.r12,hreturn.frame.r13,hreturn.frame.r14,hreturn.frame.r15⟩
  exact cont ⟨after,next⟩
    (by simp only [after,next,Int64.add_assoc,show (5+10 : Int64)=15 by decide])
    hafter hz

/-- The six actual argument instructions, CALL, supplied Linux effect and
MAP_FAILED test compose in ten steps with the byte model and caller frame. -/
theorem mmap_prepared_path_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (errnoAddress : UInt64) (bytes : ByteArray) (fd : UInt32) (runtime : MachineState → Effects)
    (large : Bool) (fsBase : BitVec 64) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcodeArgs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,5,8,13,18] →
      BytesAt e.dmem pc.toBitVec mmapArgsBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hcodeCall : ∀ e : MachineData, BytesAt e.dmem (pc+21).toBitVec [0xe8,a,b,c,z] →
      execute ⟨e,pc+21⟩ = stepWith fetchF ⟨e,pc+21⟩)
    (hruntime : ∀ e : MachineData, execute ⟨e,entry⟩ = runtime ⟨e,entry⟩)
    (hcodeResult : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem (pc+26).toBitVec (mmapResultBytes large) →
      execute ⟨e,(pc+26)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(pc+26)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec mmapArgsBytes)
    (hcCall : BytesAt d.dmem (pc+21).toBitVec [0xe8,a,b,c,z])
    (hcResult : BytesAt d.dmem (pc+26).toBitVec (mmapResultBytes large))
    (ht : entry = pc+26+rel32Offset a b c z)
    (hsArgs : ∀ off : Nat, off ∈ [0,3,5,8,13,18] → pc+.ofNat off ≠ stop)
    (hsCall : pc+21 ≠ stop) (hsEntry : entry ≠ stop)
    (hsResult : ∀ off : Nat, off ∈ [0,4] → (pc+26)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hResultOwned : ∀ i, i < 10 → owned ((pc+26).toBitVec+BitVec.ofNat 64 i))
    (havailable : ∀ af : Bool, available (nearCallData (mmapArgsData d af) (pc+26)))
    (halign : (nearCallData d (pc+26)).regs.rsp.toNat % 16 = 8)
    (hsize : d.regs.r12.toNat = bytes.size) (hfd : d.regs.rbx.toUInt32 = fd)
    (hcontract : LibcMmapContract owned available live errnoAddress bytes fd entry runtime)
    (hLiveFrame : ∀ e newer : MachineData, newer.dmem = e.dmem →
      newer.regs.rsp = e.regs.rsp → live e → live newer)
    (cont : ∀ af : Bool, ∀ t : MachineState,
      t.pc = (if t.data.regs.rax.toBitVec == 0xffffffffffffffff#64
        then mmapResultTarget large (pc+26) else pc+36) →
      LibcMmapReturn owned live errnoAddress bytes (nearCallData (mmapArgsData d af) (pc+26)) t →
      t.data.status.zf = (t.data.regs.rax.toBitVec == 0xffffffffffffffff#64) →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+10) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+4)+6) ⟨d,pc⟩
  refine mmap_args_loaded execute fsBase d pc stop (fuel+4) post hcodeArgs hcArgs hsArgs ?_
  intro af
  have hfdPrepared : (mmapArgsData d af).regs.r8.toUInt32 = fd := by
    change UInt32.ofBitVec (((d.regs.rbx.toBitVec.take 32).zeroExtend 64).take 32) = fd
    rw [BitVec.take_zeroExtend_32]
    exact hfd
  refine mmap_path_loaded execute owned available live errnoAddress bytes fd runtime large fsBase
    (mmapArgsData d af) (pc+21) entry stop a b c z oldCall fuel post
    (hcodeCall _ hcCall) (hruntime _) ?_ hcCall ?_ ?_ hsCall hsEntry ?_
    hslot hseparate ?_ ?_ halign rfl hsize rfl rfl hfdPrepared rfl hcontract hLiveFrame ?_
  · simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using hcodeResult
  · simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide,mmapArgsData] using hcResult
  · simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using ht
  · simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using hsResult
  · simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using hResultOwned
  · simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using havailable af
  · intro t hpc hreturn hz
    apply cont af t
    · simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide,
        show (21+15 : Int64)=36 by decide] using hpc
    · simpa only [Int64.add_assoc,show (21+5 : Int64)=26 by decide] using hreturn
    · exact hz

end Mochi.Machine.Mmap
