import MochiMmap.ObjectAllocCode

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The complete IO size/CALL/runtime/guard path reaches its result stores
with both writable words and retained caller bytes derived from the existing
allocator contract and the proved pushed-return-address frame. -/
theorem io_alloc_ready_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData false d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData false d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData false d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData false d) (pc+5+5),entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes false))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large))
    (hGuardOwned : ∀ i, i < (ioAllocGuardBytes large).length →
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
  apply io_alloc_guard_return execute owned large fsBase (objectAllocArgsData false d) t
    (pc+5+5) stop fuel post hpc halloc hguard hcGuard hGuardOwned hStackSeparate hsGuard
  intro af
  apply cont t hpc halloc af oldHead oldPayload hFrame
  · simpa only [BitVec.add_zero] using hHead
  · exact hPayload
  · intro p hp i hi
    exact halloc.fresh p hp i (by rw [hrequested]; exact hi)

/-- The complete external size/CALL/runtime/guard path publishes the new
object pointer in RBX and derives its writable header and paired pointer
storage, together with retained caller bytes and fresh-heap separation. -/
theorem external_alloc_ready_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData true d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData true d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData true d) (pc+5+5),entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3,6] →
      BytesAt e.dmem (pc+5+5).toBitVec (externalAllocGuardBytes large) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes true))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (externalAllocGuardBytes large))
    (hGuardOwned : ∀ i, i < (externalAllocGuardBytes large).length →
      owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3,6] → (pc+5+5)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData (objectAllocArgsData true d) (pc+5+5)))
    (halign : (nearCallData (objectAllocArgsData true d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (cont : ∀ t : MachineState, t.pc=pc+5+5 →
      AllocAbiReturn owned (nearCallData (objectAllocArgsData true d) (pc+5+5)) t →
      ∀ (af : Bool) (oldHead oldPair : Int),
      let next := {t.data with
        regs := {t.data.regs with rbx := t.data.regs.rax}
        status := StatusFlags.from_result t.data.regs.rax.toBitVec ⟨false,af,false⟩}
      (∀ p, owned p → next.dmem.get? p=d.dmem.get? p) →
      Mem.loadInt next.dmem next.regs.rax.toBitVec 8=some oldHead →
      Mem.loadInt next.dmem (next.regs.rax.toBitVec+8#64) 16=some oldPair →
      (∀ p, owned p → ∀ i, i < 24 → p ≠ next.regs.rax.toBitVec+BitVec.ofNat 64 i) →
      runsWith execute stop post fuel ⟨next,(pc+5+5)+12⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+3)+3) ⟨d,pc⟩
  apply object_alloc_call_loaded execute true fsBase owned available runtime d pc entry stop
    a b c z oldCallSlot (fuel+3) post hargs hcall hruntime hcArgs hcCall ht
    hsArgs hsCall hsEntry hslot havailable halign hcontract
  intro t hpc halloc
  have hrequested : (nearCallData (objectAllocArgsData true d) (pc+5+5)).regs.rdi.toNat=24 := rfl
  obtain ⟨oldHead,hHead⟩ := halloc.storage 0 8 (by rw [hrequested]; decide)
  obtain ⟨oldPair,hPayload⟩ := halloc.storage 8 16 (by rw [hrequested]; decide)
  have hFrame : ∀ p, owned p → t.data.dmem.get? p=d.dmem.get? p :=
    AllocAbiReturn.nearCall_memory (d := objectAllocArgsData true d) (pc+5+5) halloc hStackSeparate
  apply external_alloc_guard_return execute owned large fsBase (objectAllocArgsData true d) t
    (pc+5+5) stop fuel post hpc halloc hguard hcGuard hGuardOwned hStackSeparate hsGuard
  intro af
  apply cont t hpc halloc af oldHead oldPair hFrame
  · simpa only [BitVec.add_zero] using hHead
  · exact hPayload
  · intro p hp i hi
    exact halloc.fresh p hp i (by rw [hrequested]; exact hi)

end Mochi.Machine.Mmap
