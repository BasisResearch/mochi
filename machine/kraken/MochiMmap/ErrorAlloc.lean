import MochiMmap.ObjectAllocCode

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The error-result allocator has the same fixed guard in both layouts. -/
def errorAllocGuardBytes : List UInt8 := [0x48,0x85,0xc0,0x0f,0x84,0xdb,0,0,0]

def errorObjectMoveBytes : List UInt8 := [0x48,0x89,0xc3]

theorem error_alloc_guard_fetch_0 (fsBase : BitVec 64) {mem : DataMem}
    (pc : Int64) (hc : BytesAt mem pc.toBitVec errorAllocGuardBytes) :
    fetchG fsBase mem pc=some ⟨3,plain .W64 (.test (reg .rax .W64) (operand .rax .W64))⟩ := by
  simpa only [fetchG,show Int64.ofNat 0=(0 : Int64) by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem error_alloc_guard_fetch_3 (fsBase : BitVec 64) {mem : DataMem}
    (pc : Int64) (hc : BytesAt mem pc.toBitVec errorAllocGuardBytes) :
    fetchG fsBase mem (pc+3)=some ⟨6,.branch (some .z) (pc+228)⟩ := by
  have h := fetchWith_of_loaded_at (decodeG fsBase) hc 3 (by decide)
    (d := ⟨6,.branch (some .z) ((pc+.ofNat 3)+6+219)⟩) (by rfl)
  simpa only [fetchG,Int64.add_assoc,show Int64.ofNat 3=(3 : Int64) by rfl,
    show (3+(6+219) : Int64)=228 by decide] using h

theorem error_alloc_guard_loaded (execute : MachineState → Effects)
    (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec errorAllocGuardBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec errorAllocGuardBytes)
    (hs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (hnonnull : d.regs.rax.toBitVec ≠ 0#64)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{d with status := StatusFlags.from_result d.regs.rax.toBitVec ⟨false,af,false⟩},pc+9⟩) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  have h0 : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩ := by
    simpa using hcode d 0 (by decide) hc
  have hs0 : pc ≠ stop := by simpa using hs 0 (by decide)
  refine runsWith_step h0 hs0 (error_alloc_guard_fetch_0 fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 3 (by decide) hc) (hs 3 (by decide))
    (error_alloc_guard_fetch_3 fsBase pc hc) ?_
  simpa [instruction,Effects.All,CondCode.interp,StatusFlags.from_result,hnonnull,Int64.add_assoc] using cont af

theorem error_object_move_fetch (fsBase : BitVec 64) {mem : DataMem}
    (pc : Int64) (hc : BytesAt mem pc.toBitVec errorObjectMoveBytes) :
    fetchG fsBase mem pc=some ⟨3,plain .W64 (.mov (reg .rbx .W64) (operand .rax .W64))⟩ := by
  simpa only [fetchG,show Int64.ofNat 0=(0 : Int64) by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem error_object_move_loaded (execute : MachineState → Effects)
    (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec errorObjectMoveBytes) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel ⟨{d with regs := {d.regs with rbx := d.regs.rax}},pc+3⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (error_object_move_fetch fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  exact cont

/-- The error guard consumes the existing allocator result and retained code RAM. -/
theorem error_alloc_guard_return (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64)
    (caller : MachineData) (t : MachineState) (pc stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hpc : t.pc=pc) (halloc : AllocAbiReturn owned (nearCallData caller pc) t)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec (errorAllocGuardBytes) →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt caller.dmem pc.toBitVec (errorAllocGuardBytes))
    (hCodeOwned : ∀ i, i < (errorAllocGuardBytes).length →
      owned (pc.toBitVec+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (cont : ∀ af : Bool, runsWith execute stop post fuel
      ⟨{t.data with status := StatusFlags.from_result t.data.regs.rax.toBitVec ⟨false,af,false⟩},pc+9⟩) :
    runsWith execute stop post (fuel+2) t := by
  have hFrame := halloc.nearCall_memory pc hStackSeparate
  have hBytes : BytesAt t.data.dmem pc.toBitVec (errorAllocGuardBytes) :=
    bytesAt_frame hFrame hCodeOwned hc
  change runsWith execute stop post (fuel+2) ⟨t.data,t.pc⟩
  rw [hpc]
  exact error_alloc_guard_loaded execute fsBase t.data pc stop fuel post
    hcode hBytes hs halloc.nonnull_bits cont

/-- The complete error-result allocation prefix derives its writable words,
nonnull guard, fresh heap and caller frame through the actual CALL. -/
theorem error_alloc_ready_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData false d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData false d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData false d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData false d) (pc+5+5),entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem (pc+5+5).toBitVec (errorAllocGuardBytes) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes false))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (errorAllocGuardBytes))
    (hGuardOwned : ∀ i, i < (errorAllocGuardBytes).length →
      owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3] → (pc+5+5)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData (objectAllocArgsData false d) (pc+5+5)))
    (halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (cont : ∀ t : MachineState, t.pc=pc+5+5 →
      AllocAbiReturn owned (nearCallData (objectAllocArgsData false d) (pc+5+5)) t →
      ∀ (af : Bool) (oldHead oldPayload : Int),
      let next := {t.data with status := StatusFlags.from_result t.data.regs.rax.toBitVec ⟨false,af,false⟩}
      (∀ p, owned p → next.dmem.get? p=d.dmem.get? p) →
      Mem.loadInt next.dmem next.regs.rax.toBitVec 8=some oldHead →
      Mem.loadInt next.dmem (next.regs.rax.toBitVec+8#64) 8=some oldPayload →
      (∀ p, owned p → ∀ i, i < 16 → p ≠ next.regs.rax.toBitVec+BitVec.ofNat 64 i) →
      runsWith execute stop post fuel ⟨next,(pc+5+5)+9⟩) :
    runsWith execute stop post (fuel+5) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+2)+3) ⟨d,pc⟩
  apply object_alloc_call_loaded execute false fsBase owned available runtime d pc entry stop
    a b c z oldCallSlot (fuel+2) post hargs hcall hruntime hcArgs hcCall ht
    hsArgs hsCall hsEntry hslot havailable halign hcontract
  intro t hpc halloc
  have hrequested : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rdi.toNat=16 := rfl
  obtain ⟨oldHead,hHead⟩ := halloc.storage 0 8 (by rw [hrequested]; decide)
  obtain ⟨oldPayload,hPayload⟩ := halloc.storage 8 8 (by rw [hrequested]; decide)
  have hFrame : ∀ p, owned p → t.data.dmem.get? p=d.dmem.get? p :=
    AllocAbiReturn.nearCall_memory (d := objectAllocArgsData false d) (pc+5+5) halloc hStackSeparate
  apply error_alloc_guard_return execute owned fsBase (objectAllocArgsData false d) t
    (pc+5+5) stop fuel post hpc halloc hguard hcGuard hGuardOwned hStackSeparate hsGuard
  intro af
  apply cont t hpc halloc af oldHead oldPayload hFrame
  · simpa only [BitVec.add_zero] using hHead
  · exact hPayload
  · intro p hp i hi
    exact halloc.fresh p hp i (by rw [hrequested]; exact hi)

end Mochi.Machine.Mmap
