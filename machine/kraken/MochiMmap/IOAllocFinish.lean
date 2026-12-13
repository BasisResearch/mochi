import MochiMmap.ObjectAllocReady
import MochiMmap.ErrorAlloc
import MochiMmap.IOFinish
import MochiMmap.IOErrorFinish
import MochiMmap.OpenLoopFrame

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The returned physical IO object has its complete header and payload,
with the original System V caller and selected pre-existing RAM restored. -/
structure IOObjectReturn (owned : BitVec 64 → Prop) (before : DataMem)
    (caller : MachineData) (error : Bool) (payload : UInt64) (t : MachineState) : Prop where
  frame : ByteReturn owned {caller with dmem := before} t.data.regs.rax.toUInt8 t
  nonnull : t.data.regs.rax ≠ 0
  header : Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 8 =
    some ((ioResultHeader error).toNat : Int)
  payloadWord : Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+8#64) 8 = some (payload.toNat : Int)
  tag : Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+7#64) 1 = some (if error then 1 else 0)

theorem io_object_return_of_words (owned : BitVec 64 → Prop)
    (error : Bool) (d caller : MachineData) (before : DataMem) (t : MachineState)
    (hreturn : U8Result {caller with dmem := (ioResultWordsData error d).dmem,zmms := d.zmms} d.regs.rax t)
    (hnonnull : d.regs.rax ≠ 0)
    (hframe : ∀ p, owned p → (ioResultWordsData error d).dmem.get? p=before.get? p) :
    IOObjectReturn owned before caller error d.regs.rbx t := by
  have hfields := io_result_words_fields error d
  have hbyte := ByteReturn.ofWord owned hreturn
  rcases hreturn with ⟨hax,hmem,_⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨by rw [hax],?_,hbyte.stack,hbyte.rbx,hbyte.rbp,hbyte.r12,hbyte.r13,hbyte.r14,hbyte.r15⟩
    intro p hp
    exact (hbyte.memory p hp).trans (hframe p hp)
  · simpa only [hax] using hnonnull
  · simpa only [hax,hmem] using hfields.1
  · simpa only [hax,hmem] using hfields.2.1
  · simpa only [hax,hmem] using hfields.2.2

/-- The physical return frame retains every represented mapping whose
external object, native header and mapped tail belong to the selected RAM. -/
theorem IOObjectReturn.mapMemory {owned : BitVec 64 → Prop} {before : DataMem}
    {caller : MachineData} {error : Bool} {value : UInt64} {t : MachineState}
    {object map payload size : UInt64} {byte : BitVec 64 → UInt8}
    (h : IOObjectReturn owned before caller error value t)
    (hMap : MapMemory before object map payload size byte)
    (hObjectOwned : ∀ i, i < 24 → owned (object.toBitVec+BitVec.ofNat 64 i))
    (hNativeOwned : ∀ i, i < 32 → owned (map.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i →
      owned (payload.toBitVec+BitVec.ofNat 64 i)) :
    MapMemory t.data.dmem object map payload size byte := by
  apply hMap.frame_tail
  · intro i hi
    exact h.frame.memory _ (hObjectOwned i hi)
  · intro i hi
    exact h.frame.memory _ (hNativeOwned i hi)
  · intro i hi h16
    exact h.frame.memory _ (hPayloadOwned i hi h16)

/-- The complete error allocation and return path derives all result storage
from the allocator, retains caller resources and returns its exact error word. -/
theorem error_alloc_finish_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot canary : Int)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData false d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData false d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData false d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData false d) (pc+5+5),entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem (pc+5+5).toBitVec errorAllocGuardBytes →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hwords : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
      BytesAt e.dmem (pc+19).toBitVec (ioResultWordsBytes true) →
      execute ⟨e,(pc+19)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+.ofNat off⟩)
    (hload : ∀ e : MachineData, BytesAt e.dmem ((pc+19)+17).toBitVec (openEpilogueBytes large) →
      execute ⟨e,(pc+19)+17⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+17⟩)
    (hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem (((pc+19)+17)+8).toBitVec canaryCheckBytes →
      execute ⟨e,(((pc+19)+17)+8)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,(((pc+19)+17)+8)+.ofNat off⟩)
    (hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem (((pc+19)+17)+23).toBitVec (openReturnBytes large) →
      execute ⟨e,(((pc+19)+17)+23)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,(((pc+19)+17)+23)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes false))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec errorAllocGuardBytes)
    (hcWords : BytesAt d.dmem (pc+19).toBitVec (ioResultWordsBytes true))
    (hcEpilogue : BytesAt d.dmem ((pc+19)+17).toBitVec (openEpilogueBytes large))
    (hGuardOwned : ∀ i, i < errorAllocGuardBytes.length → owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hWordsOwned : ∀ i, i < 17 → owned ((pc+19).toBitVec+BitVec.ofNat 64 i))
    (hEpilogueOwned : ∀ i, i < 37 → owned (((pc+19)+17).toBitVec+BitVec.ofNat 64 i))
    (hStackOwned : ∀ i, i < 40 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → owned (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3] → (pc+5+5)+.ofNat off ≠ stop)
    (hsWords : ∀ off : Nat, off ∈ [0,10,14] → (pc+19)+.ofNat off ≠ stop)
    (hsEpilogue : ∀ off : Nat, off < 37 → ((pc+19)+17)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData (objectAllocArgsData false d) (pc+5+5)))
    (halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (hStack : OpenReturnStack large d caller stop)
    (hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary)
    (hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary) :
    runsWith execute stop (IOObjectReturn owned d.dmem caller true d.regs.rbx) 17 ⟨d,pc⟩ := by
  apply error_alloc_ready_loaded execute owned fsBase available runtime d pc entry stop
    a b c z oldCallSlot 12 _ hargs hcall hruntime hguard hcArgs hcCall hcGuard hGuardOwned
    hStackSeparate ht hsArgs hsCall hsEntry hsGuard hslot havailable halign hcontract
  intro t hpc halloc af oldHead oldPayload next hFrame hHead hPayload hSeparate
  have hAbi := ByteReturn.nearLoopFrame owned (objectAllocArgsData false d) (pc+5+5) _ t
    ⟨rfl,halloc.memory,halloc.stack,halloc.rbx,halloc.rbp,halloc.r12,halloc.r13,halloc.r14,halloc.r15⟩
    hStackSeparate
  have hRegs : OpenLoopFrame owned d next :=
    ⟨hFrame,hAbi.stack,hAbi.path,hAbi.r12,hAbi.r13,hAbi.r14,hAbi.r15⟩
  have hStackNext : OpenReturnStack large next caller stop :=
    OpenReturnStack.frame owned large d next caller stop hStack hRegs.stack hRegs.r14 hRegs.r15
      hFrame (by
        intro offset ho i hi
        have hbound : offset ≤ 32 := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl <;> omega
        simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hStackOwned (offset+i) (by omega))
  have hWordsNext : BytesAt next.dmem (pc+19).toBitVec (ioResultWordsBytes true) :=
    bytesAt_frame hFrame (by simpa [ioResultWordsBytes,ioResultHeaderBytes] using hWordsOwned) hcWords
  have hEpilogueNext : BytesAt next.dmem ((pc+19)+17).toBitVec (openEpilogueBytes large) :=
    bytesAt_frame hFrame (by cases large <;> simpa [openEpilogueBytes,canaryCheckBytes,
      canaryLoadBytes,canarySubBytes,openReturnBytes] using hEpilogueOwned) hcEpilogue
  have hTlsNext := (loadInt_frame (fsBase+40#64) 8 hFrame hTlsOwned).trans hTls
  have hCanaryNext : Mem.loadInt next.dmem
      (next.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary := by
    rw [hRegs.stack]
    exact (loadInt_frame _ 8 hFrame hCanaryOwned).trans hCanary
  have hfinish := io_error_finish_loaded execute owned large fsBase next caller (pc+19) stop
    canary oldHead oldPayload hwords hload hcheck hreturn hWordsNext hEpilogueNext hWordsOwned
    hEpilogueOwned (by simpa only [hRegs.stack] using hStackOwned) hTlsOwned
    (by simpa only [hRegs.stack] using hCanaryOwned) hSeparate hsWords hsEpilogue hHead hPayload
    hStackNext hTlsNext hCanaryNext
  have hStoredFrame : ∀ p, owned p → (ioResultWordsData true next).dmem.get? p=d.dmem.get? p := by
    intro p hp
    have hTail : ∀ i, i < 8 → p ≠ next.regs.rax.toBitVec+8#64+BitVec.ofNat 64 i := by
      intro i hi
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hSeparate p hp (8+i) (by omega)
    have hHeadSeparate : ∀ i, i < 8 → p ≠ next.regs.rax.toBitVec+BitVec.ofNat 64 i :=
      fun i hi => hSeparate p hp i (by omega)
    exact (Mem.get?_storeInt_of_ne _ _ p 8 _ hHeadSeparate).trans
      ((Mem.get?_storeInt_of_ne _ _ p 8 _ hTail).trans (hFrame p hp))
  have hbx : next.regs.rbx=d.regs.rbx := halloc.rbx
  apply runsWith_post_mono (fun final hf => ?_) (by
    simpa only [Int64.add_assoc,show (5+(5+9) : Int64)=19 by decide] using hfinish)
  simpa only [hbx] using io_object_return_of_words owned true next caller d.dmem final hf
    halloc.nonnull hStoredFrame

/-- The complete success allocation and return path derives both IO words
from the allocator, follows its jump and restores the original caller while
retaining the represented mapping and its saved native header. -/
theorem io_alloc_finish_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (large : Bool) (fsBase : BitVec 64)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (map mapped size : UInt64) (byte : BitVec 64 → UInt8)
    (pc entry stop : Int64) (a b c z : UInt8) (oldCallSlot canary : Int)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨objectAllocArgsData false d,pc+5⟩=
      stepWith fetchF ⟨objectAllocArgsData false d,pc+5⟩)
    (hruntime : execute ⟨nearCallData (objectAllocArgsData false d) (pc+5+5),entry⟩=
      runtime ⟨nearCallData (objectAllocArgsData false d) (pc+5+5),entry⟩)
    (hguard : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large) →
      execute ⟨e,(pc+5+5)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+5+5)+.ofNat off⟩)
    (hwords : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,10,14] →
      BytesAt e.dmem (pc+19).toBitVec (ioResultWordsBytes false) →
      execute ⟨e,(pc+19)+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+.ofNat off⟩)
    (hjump : ∀ e : MachineData, BytesAt e.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large) →
      execute ⟨e,(pc+19)+17⟩=stepWith (fetchG fsBase) ⟨e,(pc+19)+17⟩)
    (hload : ∀ e : MachineData, BytesAt e.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large) →
      execute ⟨e,ioSuccessEpiloguePC large (pc+19)⟩=stepWith (fetchG fsBase) ⟨e,ioSuccessEpiloguePC large (pc+19)⟩)
    (hcheck : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9] →
      BytesAt e.dmem ((ioSuccessEpiloguePC large (pc+19))+8).toBitVec canaryCheckBytes →
      execute ⟨e,((ioSuccessEpiloguePC large (pc+19))+8)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,((ioSuccessEpiloguePC large (pc+19))+8)+.ofNat off⟩)
    (hreturn : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,7,8,9,11,13] →
      BytesAt e.dmem ((ioSuccessEpiloguePC large (pc+19))+23).toBitVec (openReturnBytes large) →
      execute ⟨e,((ioSuccessEpiloguePC large (pc+19))+23)+.ofNat off⟩=
        stepWith (fetchG fsBase) ⟨e,((ioSuccessEpiloguePC large (pc+19))+23)+.ofNat off⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec (objectAllocArgsBytes false))
    (hcCall : BytesAt d.dmem (pc+5).toBitVec [0xe8,a,b,c,z])
    (hcGuard : BytesAt d.dmem (pc+5+5).toBitVec (ioAllocGuardBytes large))
    (hcWords : BytesAt d.dmem (pc+19).toBitVec (ioResultWordsBytes false))
    (hcJump : BytesAt d.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large))
    (hcEpilogue : BytesAt d.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large))
    (hGuardOwned : ∀ i, i < (ioAllocGuardBytes large).length → owned ((pc+5+5).toBitVec+BitVec.ofNat 64 i))
    (hWordsOwned : ∀ i, i < 17 → owned ((pc+19).toBitVec+BitVec.ofNat 64 i))
    (hJumpOwned : ∀ i, i < 2 → owned (((pc+19)+17).toBitVec+BitVec.ofNat 64 i))
    (hEpilogueOwned : ∀ i, i < 37 → owned ((ioSuccessEpiloguePC large (pc+19)).toBitVec+BitVec.ofNat 64 i))
    (hStackOwned : ∀ i, i < 40 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → owned (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → owned
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 i))
    (hStackSeparate : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (ht : entry=pc+5+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+5 ≠ stop) (hsEntry : entry ≠ stop)
    (hsGuard : ∀ off : Nat, off ∈ [0,3] → (pc+5+5)+.ofNat off ≠ stop)
    (hsWords : ∀ off : Nat, off ∈ [0,10,14] → (pc+19)+.ofNat off ≠ stop)
    (hsJump : (pc+19)+17 ≠ stop)
    (hsEpilogue : ∀ off : Nat, off < 37 → (ioSuccessEpiloguePC large (pc+19))+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData (objectAllocArgsData false d) (pc+5+5)))
    (halign : (nearCallData (objectAllocArgsData false d) (pc+5+5)).regs.rsp.toNat % 16=8)
    (hcontract : AllocAbiContract owned available entry runtime)
    (hStack : OpenReturnStack large d caller stop)
    (hTls : Mem.loadInt d.dmem (fsBase+40#64) 8=some canary)
    (hCanary : Mem.loadInt d.dmem
      (d.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary)
    (hMap : MapMemory d.dmem d.regs.rbx map mapped size byte)
    (hObjectOwned : ∀ i, i < 24 → owned (d.regs.rbx.toBitVec+BitVec.ofNat 64 i))
    (hNativeOwned : ∀ i, i < 32 → owned (map.toBitVec+BitVec.ofNat 64 i))
    (hPayloadOwned : ∀ i, i < size.toNat → 16 ≤ i → owned (mapped.toBitVec+BitVec.ofNat 64 i)) :
    runsWith execute stop (fun returned =>
      IOObjectReturn owned d.dmem caller false d.regs.rbx returned ∧
      MapMemory returned.data.dmem d.regs.rbx map mapped size byte) 18 ⟨d,pc⟩ := by
  apply io_alloc_ready_loaded execute owned large fsBase available runtime d pc entry stop
    a b c z oldCallSlot 13 _ hargs hcall hruntime hguard hcArgs hcCall hcGuard hGuardOwned
    hStackSeparate ht hsArgs hsCall hsEntry hsGuard hslot havailable halign hcontract
  intro t hpc halloc af oldHead oldPayload next hFrame hHead hPayload hSeparate
  have hAbi := ByteReturn.nearLoopFrame owned (objectAllocArgsData false d) (pc+5+5) _ t
    ⟨rfl,halloc.memory,halloc.stack,halloc.rbx,halloc.rbp,halloc.r12,halloc.r13,halloc.r14,halloc.r15⟩
    hStackSeparate
  have hRegs : OpenLoopFrame owned d next :=
    ⟨hFrame,hAbi.stack,hAbi.path,hAbi.r12,hAbi.r13,hAbi.r14,hAbi.r15⟩
  have hStackNext : OpenReturnStack large next caller stop :=
    OpenReturnStack.frame owned large d next caller stop hStack hRegs.stack hRegs.r14 hRegs.r15
      hFrame (by
        intro offset ho i hi
        have hbound : offset ≤ 32 := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl <;> omega
        simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hStackOwned (offset+i) (by omega))
  have hWordsNext : BytesAt next.dmem (pc+19).toBitVec (ioResultWordsBytes false) :=
    bytesAt_frame hFrame (by simpa [ioResultWordsBytes,ioResultHeaderBytes] using hWordsOwned) hcWords
  have hJumpNext : BytesAt next.dmem ((pc+19)+17).toBitVec (ioSuccessJumpBytes large) :=
    bytesAt_frame hFrame (by simpa [ioSuccessJumpBytes] using hJumpOwned) hcJump
  have hEpilogueNext : BytesAt next.dmem (ioSuccessEpiloguePC large (pc+19)).toBitVec (openEpilogueBytes large) :=
    bytesAt_frame hFrame (by cases large <;> simpa [openEpilogueBytes,canaryCheckBytes,
      canaryLoadBytes,canarySubBytes,openReturnBytes] using hEpilogueOwned) hcEpilogue
  have hTlsNext := (loadInt_frame (fsBase+40#64) 8 hFrame hTlsOwned).trans hTls
  have hCanaryNext : Mem.loadInt next.dmem
      (next.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8=some canary := by
    rw [hRegs.stack]
    exact (loadInt_frame _ 8 hFrame hCanaryOwned).trans hCanary
  have hfinish := io_success_finish_loaded execute owned large fsBase next caller (pc+19) stop
    canary oldHead oldPayload hwords hjump hload hcheck hreturn hWordsNext hJumpNext hEpilogueNext hWordsOwned hJumpOwned
    hEpilogueOwned (by simpa only [hRegs.stack] using hStackOwned) hTlsOwned
    (by simpa only [hRegs.stack] using hCanaryOwned) hSeparate hsWords hsJump hsEpilogue hHead hPayload
    hStackNext hTlsNext hCanaryNext
  have hStoredFrame : ∀ p, owned p → (ioResultWordsData false next).dmem.get? p=d.dmem.get? p := by
    intro p hp
    have hTail : ∀ i, i < 8 → p ≠ next.regs.rax.toBitVec+8#64+BitVec.ofNat 64 i := by
      intro i hi
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using hSeparate p hp (8+i) (by omega)
    have hHeadSeparate : ∀ i, i < 8 → p ≠ next.regs.rax.toBitVec+BitVec.ofNat 64 i :=
      fun i hi => hSeparate p hp i (by omega)
    exact (Mem.get?_storeInt_of_ne _ _ p 8 _ hHeadSeparate).trans
      ((Mem.get?_storeInt_of_ne _ _ p 8 _ hTail).trans (hFrame p hp))
  have hbx : next.regs.rbx=d.regs.rbx := halloc.rbx
  apply runsWith_post_mono (fun final hf => ?_) (by
    simpa only [Int64.add_assoc,show (5+(5+9) : Int64)=19 by decide] using hfinish)
  have hIO := io_object_return_of_words owned false next caller d.dmem final hf
    halloc.nonnull hStoredFrame
  exact ⟨by simpa only [hbx] using hIO,
    hIO.mapMemory hMap hObjectOwned hNativeOwned hPayloadOwned⟩

end Mochi.Machine.Mmap
