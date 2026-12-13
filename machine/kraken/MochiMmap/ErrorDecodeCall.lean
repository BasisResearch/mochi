import MochiMmap.ErrorRoute

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The common decoder CALL retains the original selected caller and exact
error representation independently of the route that prepared its arguments. -/
theorem DecodeErrorReturn.call_frame (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (d : MachineData) (ret : Int64) (t : MachineState)
    (h : DecodeErrorReturn owned live rep number path (nearCallData d ret) t)
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    OpenLoopFrame owned d t.data ∧ t.data.regs.rbx=d.regs.rbx ∧
      rep t.data.dmem t.data.regs.rax number path ∧ live t.data := by
  have hf := ByteReturn.nearLoopFrame owned d ret _ t h.toByteReturn hSeparate
  exact ⟨hf,h.rbx,h.decoded,h.live⟩

/-- The shared decoder CALL, standard return and full-word publication execute
in three steps after any of the actual error argument routes. -/
theorem decode_error_call_published_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (fsBase : BitVec 64) (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcall : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩=runtime ⟨nearCallData d (pc+5),entry⟩)
    (hmove : ∀ e : MachineData, BytesAt e.dmem (pc+5).toBitVec errorObjectMoveBytes →
      execute ⟨e,pc+5⟩=stepWith (fetchG fsBase) ⟨e,pc+5⟩)
    (hcCall : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (hcMove : BytesAt d.dmem (pc+5).toBitVec errorObjectMoveBytes)
    (hMoveOwned : ∀ i, i < errorObjectMoveBytes.length →
      owned ((pc+5).toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (ht : entry=pc+5+rel32Offset a b c z)
    (hsCall : pc ≠ stop) (hsEntry : entry ≠ stop) (hsMove : pc+5 ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8)
    (hnumber : d.regs.rdi.toUInt32=number) (hpath : d.regs.rsi=path)
    (hcontract : DecodeErrorContract owned available live rep number path entry runtime)
    (hLiveFrame : ∀ before after : MachineData, after.dmem=before.dmem →
      after.regs.rsp=before.regs.rsp → live before → live after)
    (cont : ∀ e : MachineData, OpenLoopFrame owned d e →
      rep e.dmem e.regs.rbx number path → live e →
      runsWith execute stop post fuel ⟨e,pc+8⟩) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+1)+2) ⟨d,pc⟩
  apply decode_error_call_loaded execute owned available live rep number path runtime d pc entry stop
    a b c z oldCall (fuel+1) post hcall hruntime hcCall ht hsCall hsEntry hslot havailable halign
    hnumber hpath hcontract
  intro t hpc hreturned
  obtain ⟨hf,_,hrep,hlive⟩ := hreturned.call_frame owned live rep number path d (pc+5) t hSeparate
  have hc : BytesAt t.data.dmem (pc+5).toBitVec errorObjectMoveBytes :=
    bytesAt_frame hf.memory hMoveOwned hcMove
  change runsWith execute stop post (fuel+1) ⟨t.data,t.pc⟩
  rw [hpc]
  apply error_object_move_loaded execute fsBase t.data (pc+5) stop fuel post
    (hmove t.data hc) hc hsMove
  let next := {t.data with regs := {t.data.regs with rbx := t.data.regs.rax}}
  have hframe : OpenLoopFrame owned d next :=
    ⟨hf.memory,hf.stack,hf.path,hf.r12,hf.r13,hf.r14,hf.r15⟩
  have hnextLive : live next := hLiveFrame t.data next rfl rfl hlive
  simpa only [Int64.add_assoc,show (5+3 : Int64)=8 by decide] using cont next hframe hrep hnextLive

/-- An open failure's path move and short jump compose with the shared decoder
and publication, preserving its exact errno argument and original caller. -/
theorem open_error_decode_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (fsBase : BitVec 64) (runtime : MachineState → Effects) (d : MachineData)
    (pc callPC entry stop : Int64) (a b c z : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hpathCode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hjump : execute ⟨decodeErrorPathData d,pc+3⟩=stepWith (fetchG fsBase) ⟨decodeErrorPathData d,pc+3⟩)
    (hcallPC : callPC=(pc+3)-94)
    (hcall : execute ⟨decodeErrorPathData d,callPC⟩=stepWith fetchF ⟨decodeErrorPathData d,callPC⟩)
    (hruntime : execute ⟨nearCallData (decodeErrorPathData d) (callPC+5),entry⟩=
      runtime ⟨nearCallData (decodeErrorPathData d) (callPC+5),entry⟩)
    (hmove : ∀ e : MachineData, BytesAt e.dmem (callPC+5).toBitVec errorObjectMoveBytes →
      execute ⟨e,callPC+5⟩=stepWith (fetchG fsBase) ⟨e,callPC+5⟩)
    (hcPath : BytesAt d.dmem pc.toBitVec errorPathBytes)
    (hcJump : BytesAt d.dmem (pc+3).toBitVec openErrorJumpBytes)
    (hcCall : BytesAt d.dmem callPC.toBitVec [0xe8,a,b,c,z])
    (hcMove : BytesAt d.dmem (callPC+5).toBitVec errorObjectMoveBytes)
    (hMoveOwned : ∀ i, i < errorObjectMoveBytes.length →
      owned ((callPC+5).toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (ht : entry=callPC+5+rel32Offset a b c z)
    (hsPath : pc ≠ stop) (hsJump : pc+3 ≠ stop)
    (hsCall : callPC ≠ stop) (hsEntry : entry ≠ stop) (hsMove : callPC+5 ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData (decodeErrorPathData d) (callPC+5)))
    (halign : (nearCallData (decodeErrorPathData d) (callPC+5)).regs.rsp.toNat % 16=8)
    (hnumber : d.regs.rdi.toUInt32=number) (hpath : d.regs.rbp=path)
    (hcontract : DecodeErrorContract owned available live rep number path entry runtime)
    (hLiveFrame : ∀ before after : MachineData, after.dmem=before.dmem →
      after.regs.rsp=before.regs.rsp → live before → live after)
    (cont : ∀ e : MachineData, OpenLoopFrame owned d e →
      rep e.dmem e.regs.rbx number path → live e →
      runsWith execute stop post fuel ⟨e,callPC+8⟩) :
    runsWith execute stop post (fuel+5) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+3)+2) ⟨d,pc⟩
  apply open_error_route_loaded execute fsBase d pc stop (fuel+3) post
    hpathCode hjump hcPath hcJump hsPath hsJump
  rw [← hcallPC]
  apply decode_error_call_published_loaded execute owned available live rep number path fsBase runtime
    (decodeErrorPathData d) callPC entry stop a b c z oldCall fuel post
    hcall hruntime hmove hcCall hcMove hMoveOwned hSeparate ht hsCall hsEntry hsMove hslot
    havailable halign hnumber hpath hcontract hLiveFrame
  intro e hframe hrep hlive
  have hroute : OpenLoopFrame owned d (decodeErrorPathData d) :=
    ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact cont e (hroute.trans hframe) hrep hlive

/-- The mmap failure's saved arguments and near jump compose with the shared
decoder and publication, retaining its saved errno and original caller. -/
theorem mmap_error_decode_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (fsBase : BitVec 64) (runtime : MachineState → Effects) (d : MachineData)
    (pc callPC entry stop : Int64) (a b c z : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec decodeErrorArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hjump : execute ⟨decodeErrorArgsData d,pc+6⟩=stepWith (fetchG fsBase) ⟨decodeErrorArgsData d,pc+6⟩)
    (hcallPC : callPC=(pc+6)-222)
    (hcall : execute ⟨decodeErrorArgsData d,callPC⟩=stepWith fetchF ⟨decodeErrorArgsData d,callPC⟩)
    (hruntime : execute ⟨nearCallData (decodeErrorArgsData d) (callPC+5),entry⟩=
      runtime ⟨nearCallData (decodeErrorArgsData d) (callPC+5),entry⟩)
    (hmove : ∀ e : MachineData, BytesAt e.dmem (callPC+5).toBitVec errorObjectMoveBytes →
      execute ⟨e,callPC+5⟩=stepWith (fetchG fsBase) ⟨e,callPC+5⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes)
    (hcJump : BytesAt d.dmem (pc+6).toBitVec mmapErrorJumpBytes)
    (hcCall : BytesAt d.dmem callPC.toBitVec [0xe8,a,b,c,z])
    (hcMove : BytesAt d.dmem (callPC+5).toBitVec errorObjectMoveBytes)
    (hMoveOwned : ∀ i, i < errorObjectMoveBytes.length →
      owned ((callPC+5).toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (ht : entry=callPC+5+rel32Offset a b c z)
    (hsArgs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (hsJump : pc+6 ≠ stop)
    (hsCall : callPC ≠ stop) (hsEntry : entry ≠ stop) (hsMove : callPC+5 ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData (decodeErrorArgsData d) (callPC+5)))
    (halign : (nearCallData (decodeErrorArgsData d) (callPC+5)).regs.rsp.toNat % 16=8)
    (hnumber : d.regs.r12.toUInt32=number) (hpath : d.regs.rbp=path)
    (hcontract : DecodeErrorContract owned available live rep number path entry runtime)
    (hLiveFrame : ∀ before after : MachineData, after.dmem=before.dmem →
      after.regs.rsp=before.regs.rsp → live before → live after)
    (cont : ∀ e : MachineData, OpenLoopFrame owned d e →
      rep e.dmem e.regs.rbx number path → live e →
      runsWith execute stop post fuel ⟨e,callPC+8⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+3)+3) ⟨d,pc⟩
  apply mmap_error_route_loaded execute fsBase d pc stop (fuel+3) post
    hargs hjump hcArgs hcJump hsArgs hsJump
  rw [← hcallPC]
  apply decode_error_call_published_loaded execute owned available live rep number path fsBase runtime
    (decodeErrorArgsData d) callPC entry stop a b c z oldCall fuel post
    hcall hruntime hmove hcCall hcMove hMoveOwned hSeparate ht hsCall hsEntry hsMove hslot
    havailable halign ((decode_error_args_number d).trans hnumber) hpath hcontract hLiveFrame
  intro e hframe hrep hlive
  have hroute : OpenLoopFrame owned d (decodeErrorArgsData d) :=
    ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact cont e (hroute.trans hframe) hrep hlive

/-- The native allocation failure passes actual ENOMEM twelve and the full
saved path through its near jump, decoder CALL and error publication. -/
theorem no_memory_error_decode_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (fsBase : BitVec 64) (runtime : MachineState → Effects) (d : MachineData)
    (pc callPC entry stop : Int64) (a b c z : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec noMemoryArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩)
    (hjump : execute ⟨noMemoryArgsData d,pc+8⟩=stepWith (fetchG fsBase) ⟨noMemoryArgsData d,pc+8⟩)
    (hcallPC : callPC=(pc+8)-276)
    (hcall : execute ⟨noMemoryArgsData d,callPC⟩=stepWith fetchF ⟨noMemoryArgsData d,callPC⟩)
    (hruntime : execute ⟨nearCallData (noMemoryArgsData d) (callPC+5),entry⟩=
      runtime ⟨nearCallData (noMemoryArgsData d) (callPC+5),entry⟩)
    (hmove : ∀ e : MachineData, BytesAt e.dmem (callPC+5).toBitVec errorObjectMoveBytes →
      execute ⟨e,callPC+5⟩=stepWith (fetchG fsBase) ⟨e,callPC+5⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec noMemoryArgsBytes)
    (hcJump : BytesAt d.dmem (pc+8).toBitVec noMemoryErrorJumpBytes)
    (hcCall : BytesAt d.dmem callPC.toBitVec [0xe8,a,b,c,z])
    (hcMove : BytesAt d.dmem (callPC+5).toBitVec errorObjectMoveBytes)
    (hMoveOwned : ∀ i, i < errorObjectMoveBytes.length →
      owned ((callPC+5).toBitVec+BitVec.ofNat 64 i))
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (ht : entry=callPC+5+rel32Offset a b c z)
    (hsArgs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop)
    (hsJump : pc+8 ≠ stop)
    (hsCall : callPC ≠ stop) (hsEntry : entry ≠ stop) (hsMove : callPC+5 ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData (noMemoryArgsData d) (callPC+5)))
    (halign : (nearCallData (noMemoryArgsData d) (callPC+5)).regs.rsp.toNat % 16=8)
    (hpath : d.regs.rbp=path)
    (hcontract : DecodeErrorContract owned available live rep 12 path entry runtime)
    (hLiveFrame : ∀ before after : MachineData, after.dmem=before.dmem →
      after.regs.rsp=before.regs.rsp → live before → live after)
    (cont : ∀ e : MachineData, OpenLoopFrame owned d e →
      rep e.dmem e.regs.rbx 12 path → live e →
      runsWith execute stop post fuel ⟨e,callPC+8⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  change runsWith execute stop post ((fuel+3)+3) ⟨d,pc⟩
  apply no_memory_error_route_loaded execute fsBase d pc stop (fuel+3) post
    hargs hjump hcArgs hcJump hsArgs hsJump
  rw [← hcallPC]
  apply decode_error_call_published_loaded execute owned available live rep 12 path fsBase runtime
    (noMemoryArgsData d) callPC entry stop a b c z oldCall fuel post
    hcall hruntime hmove hcCall hcMove hMoveOwned hSeparate ht hsCall hsEntry hsMove hslot
    havailable halign (no_memory_args_number d) hpath hcontract hLiveFrame
  intro e hframe hrep hlive
  have hroute : OpenLoopFrame owned d (noMemoryArgsData d) :=
    ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact cont e (hroute.trans hframe) hrep hlive

end Mochi.Machine.Mmap
