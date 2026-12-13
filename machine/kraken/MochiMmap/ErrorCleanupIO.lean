import MochiMmap.ErrorIORoutes
import MochiMmap.ErrorFree
import MochiMmap.ErrorLocateClose

namespace Mochi.Machine.Mmap

/-- The actual saved-errno/path argument moves feed the complete represented error return. -/
structure PreparedErrorIOInputs (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64) where
  code : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
    BytesAt e.dmem pc.toBitVec decodeErrorArgsBytes →
    execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  bytes : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes
  distinct : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop
  decoder : DecodeErrorIOInputs execute owned large fsBase (decodeErrorArgsData d) caller (pc+6) stop rep number path

theorem PreparedErrorIOInputs.complete (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (inputs : PreparedErrorIOInputs execute owned large fsBase d caller pc stop rep number path) :
    runsWith execute stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value number path) 24 ⟨d,pc⟩ := by
  apply decode_error_args_loaded execute fsBase d pc stop 22 _ inputs.code inputs.bytes inputs.distinct
  exact inputs.decoder.complete execute owned large fsBase (decodeErrorArgsData d) caller (pc+6) stop rep number path

/-- Native map release retains the saved errno and represented error route. -/
structure FreeMmapErrorIOInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    where
  available : MachineData → Prop
  freed : UInt64 → MachineState → Prop
  runtime : MachineState → Effects
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCall : Int
  hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩
  hcall : execute ⟨errorFreeArgsData d,pc+3⟩=stepWith fetchF ⟨errorFreeArgsData d,pc+3⟩
  hruntime : execute ⟨nearCallData (errorFreeArgsData d) ((pc+3)+5),entry⟩=
      runtime ⟨nearCallData (errorFreeArgsData d) ((pc+3)+5),entry⟩
  hcArgs : BytesAt d.dmem pc.toBitVec errorFreeArgsBytes
  hcCall : BytesAt d.dmem (pc+3).toBitVec [0xe8,a,b,c,z]
  ht : entry=((pc+3)+5)+rel32Offset a b c z
  hsArgs : pc ≠ stop
  hsCall : pc+3 ≠ stop
  hsEntry : entry ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  havailable : available (nearCallData (errorFreeArgsData d) ((pc+3)+5))
  halign : (nearCallData (errorFreeArgsData d) ((pc+3)+5)).regs.rsp.toNat % 16=8
  hcontract : FreeContract owned available freed entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  contexts : ∀ t, OpenLoopFrame owned d t.data → freed d.regs.r13 t →
    MmapErrorIOInputs execute owned large fsBase t.data caller (pc+8) stop rep number path

/-- The real native map free continues through the complete saved-errno IO return. -/
theorem FreeMmapErrorIOInputs.complete
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (inputs : FreeMmapErrorIOInputs execute owned large fsBase d caller pc stop rep number path) :
    runsWith execute stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value number path) 28 ⟨d,pc⟩ := by
  apply error_free_prepared_call_loaded
    execute owned inputs.available inputs.freed
    fsBase inputs.runtime d pc
    inputs.entry stop inputs.a inputs.b
    inputs.c inputs.z inputs.oldCall 25
    _ inputs.hargs inputs.hcall inputs.hruntime
    inputs.hcArgs inputs.hcCall inputs.ht inputs.hsArgs
    inputs.hsCall inputs.hsEntry inputs.hslot inputs.havailable
    inputs.halign inputs.hcontract
  intro t hpc hreturned hFreed
  obtain ⟨hf,_⟩ := error_free_return_frame owned d ((pc+3)+5) t hreturned inputs.separate
  rcases t with ⟨e,nextPC⟩
  have hpc8 : nextPC=pc+8 := by
    simpa only [Int64.add_assoc,show (3+5 : Int64)=8 by decide] using hpc
  subst nextPC
  have hTail := (inputs.contexts ⟨e,pc+8⟩ hf hFreed).complete execute owned large fsBase e caller
    (pc+8) stop rep number path
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨value,hIO,hRep⟩ := hfinal
  exact ⟨value,hIO.memory_frame hf.memory,hRep⟩


/-- Descriptor close retains the physical ENOMEM argument and complete IO return. -/
structure NoMemoryCloseIOInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  available : MachineData → Prop
  live : MachineData → Prop
  fd : UInt32
  runtime : MachineState → Effects
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCall : Int
  hcodeArgs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩
  hcodeCall : execute ⟨closeArgsData d,pc+2⟩=stepWith fetchF ⟨closeArgsData d,pc+2⟩
  hruntime : execute ⟨nearCallData (closeArgsData d) ((pc+2)+5),entry⟩=
      runtime ⟨nearCallData (closeArgsData d) ((pc+2)+5),entry⟩
  hcArgs : BytesAt d.dmem pc.toBitVec closeArgsBytes
  hcCall : BytesAt d.dmem (pc+2).toBitVec [0xe8,a,b,c,z]
  ht : entry=(pc+2)+5+rel32Offset a b c z
  hsArgs : pc ≠ stop
  hsCall : pc+2 ≠ stop
  hsEntry : entry ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall
  havailable : available (nearCallData (closeArgsData d) ((pc+2)+5))
  halign : (nearCallData (closeArgsData d) ((pc+2)+5)).regs.rsp.toNat % 16=8
  hfd : d.regs.rbx.toUInt32=fd
  hcontract : LibcCloseContract owned available live fd entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  contexts : ∀ e, OpenLoopFrame owned d e → live e →
    NoMemoryErrorIOInputs execute owned large fsBase e caller (pc+7) stop rep path

theorem NoMemoryCloseIOInputs.complete
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : NoMemoryCloseIOInputs execute owned large fsBase d caller pc stop rep path) :
    runsWith execute stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value 12 path) 28 ⟨d,pc⟩ := by
  apply close_prepared_call_loaded
    execute owned inputs.available inputs.live
    inputs.fd fsBase inputs.runtime d
    pc inputs.entry stop inputs.a
    inputs.b inputs.c inputs.z inputs.oldCall
    25 _ inputs.hcodeArgs inputs.hcodeCall
    inputs.hruntime inputs.hcArgs inputs.hcCall inputs.ht
    inputs.hsArgs inputs.hsCall inputs.hsEntry inputs.hslot
    inputs.havailable inputs.halign inputs.hfd inputs.hcontract
  intro t hpc hReturned
  obtain ⟨hf,_,hlive⟩ := hReturned.prepared_frame owned inputs.live d ((pc+2)+5) t inputs.separate
  rcases t with ⟨e,nextPC⟩
  have hpc7 : nextPC=pc+7 := by
    simpa only [Int64.add_assoc,show (2+5 : Int64)=7 by decide] using hpc
  subst nextPC
  have hTail := (inputs.contexts e hf hlive).complete execute owned large fsBase e caller
    (pc+7) stop rep path
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨value,hIO,hRep⟩ := hfinal
  exact ⟨value,hIO.memory_frame hf.memory,hRep⟩

/-- The errno pointer, captured value and close resources for both error cleanups. -/
structure LocateCloseInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64) (fd number : UInt32)
    where
  queryOwned : BitVec 64 → Prop
  live : MachineData → Prop
  closeAvailable : MachineData → Prop
  errnoAddress : UInt64
  queryRuntime : MachineState → Effects
  closeRuntime : MachineState → Effects
  queryEntry : Int64
  closeEntry : Int64
  qa : UInt8
  qb : UInt8
  qc : UInt8
  qz : UInt8
  ca : UInt8
  cb : UInt8
  cc : UInt8
  cz : UInt8
  oldCall : Int
  hqueryCode : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩
  hqueryRuntime : execute ⟨nearCallData d (pc+5),queryEntry⟩=
      queryRuntime ⟨nearCallData d (pc+5),queryEntry⟩
  hargsCode : ∀ e : MachineData, BytesAt e.dmem (pc+5).toBitVec closeArgsBytes →
      execute ⟨e,pc+5⟩=stepWith (fetchG fsBase) ⟨e,pc+5⟩
  hsaveCode : ∀ e : MachineData, BytesAt e.dmem ((pc+5)+2).toBitVec savedErrnoBytes →
      execute ⟨e,(pc+5)+2⟩=stepWith (fetchG fsBase) ⟨e,(pc+5)+2⟩
  hcloseCode : ∀ e : MachineData, BytesAt e.dmem (((pc+5)+2)+3).toBitVec [0xe8,ca,cb,cc,cz] →
      execute ⟨e,((pc+5)+2)+3⟩=stepWith fetchF ⟨e,((pc+5)+2)+3⟩
  hcloseRuntime : ∀ e : MachineData,
      execute ⟨e,closeEntry⟩=closeRuntime ⟨e,closeEntry⟩
  hcQuery : BytesAt d.dmem pc.toBitVec [0xe8,qa,qb,qc,qz]
  hcArgs : BytesAt d.dmem (pc+5).toBitVec closeArgsBytes
  hcSave : BytesAt d.dmem ((pc+5)+2).toBitVec savedErrnoBytes
  hcClose : BytesAt d.dmem (((pc+5)+2)+3).toBitVec [0xe8,ca,cb,cc,cz]
  hArgsOwned : ∀ i, i < 2 → queryOwned ((pc+5).toBitVec+BitVec.ofNat 64 i)
  hSaveOwned : ∀ i, i < 3 → queryOwned (((pc+5)+2).toBitVec+BitVec.ofNat 64 i)
  hCloseOwned : ∀ i, i < 5 → queryOwned ((((pc+5)+2)+3).toBitVec+BitVec.ofNat 64 i)
  hErrnoOwned : ∀ i, i < 4 → queryOwned (errnoAddress.toBitVec+BitVec.ofNat 64 i)
  hInclude : ∀ p, owned p → queryOwned p
  hSeparate : ∀ p, queryOwned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  htQuery : queryEntry=pc+5+rel32Offset qa qb qc qz
  htClose : closeEntry=(((pc+5)+2)+3)+5+rel32Offset ca cb cc cz
  hsQuery : pc ≠ stop
  hsQueryEntry : queryEntry ≠ stop
  hsArgs : pc+5 ≠ stop
  hsSave : (pc+5)+2 ≠ stop
  hsClose : ((pc+5)+2)+3 ≠ stop
  hsCloseEntry : closeEntry ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  havailable : live (nearCallData d (pc+5))
  halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8
  herrno : Mem.loadInt d.dmem errnoAddress.toBitVec 4=some (number.toNat : Int)
  hfd : d.regs.rbx.toUInt32=fd
  hqueryContract : ErrnoLocationContract queryOwned live errnoAddress queryEntry queryRuntime
  hcloseContract : LibcCloseContract owned closeAvailable live fd closeEntry closeRuntime
  hLiveSlot : ∀ e, OpenLoopFrame queryOwned d e → live e →
      ∃ word : Int, Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8=some word
  hCloseAvailable : ∀ e, OpenLoopFrame queryOwned d e → live e →
      closeAvailable (nearCallData (savedErrnoData (closeArgsData e) number) ((((pc+5)+2)+3)+5))

theorem LocateCloseInputs.continue
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (fsBase : BitVec 64) (d : MachineData) (pc stop : Int64) (fd number : UInt32)
    (inputs : LocateCloseInputs execute owned fsBase d pc stop fd number)
    (fuel : Nat) (post : MachineState → Prop)
    (cont : ∀ e : MachineData, OpenLoopFrame owned (savedErrnoData d number) e →
      e.regs.rbx=d.regs.rbx → e.regs.r12.toUInt32=number → inputs.live e →
      runsWith execute stop post fuel ⟨e,pc+15⟩) :
    runsWith execute stop post (fuel+6) ⟨d,pc⟩ := by
  exact error_locate_close_loaded
    execute owned inputs.queryOwned inputs.live
    inputs.closeAvailable inputs.errnoAddress fd number
    fsBase inputs.queryRuntime inputs.closeRuntime d
    pc inputs.queryEntry inputs.closeEntry stop
    inputs.qa inputs.qb inputs.qc inputs.qz
    inputs.ca inputs.cb inputs.cc inputs.cz
    inputs.oldCall fuel post inputs.hqueryCode
    inputs.hqueryRuntime inputs.hargsCode inputs.hsaveCode inputs.hcloseCode
    inputs.hcloseRuntime inputs.hcQuery inputs.hcArgs inputs.hcSave
    inputs.hcClose inputs.hArgsOwned inputs.hSaveOwned inputs.hCloseOwned
    inputs.hErrnoOwned inputs.hInclude inputs.hSeparate inputs.htQuery
    inputs.htClose inputs.hsQuery inputs.hsQueryEntry inputs.hsArgs
    inputs.hsSave inputs.hsClose inputs.hsCloseEntry inputs.hslot
    inputs.havailable inputs.halign inputs.herrno inputs.hfd
    inputs.hqueryContract inputs.hcloseContract inputs.hLiveSlot inputs.hCloseAvailable
    cont

/-- Captured errno survives descriptor cleanup and complete represented error return. -/
structure StatErrorIOInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (fd number : UInt32) (path : UInt64)
    where
  cleanup : LocateCloseInputs execute owned fsBase d pc stop fd number
  contexts : ∀ e, OpenLoopFrame owned (savedErrnoData d number) e →
    e.regs.rbx=d.regs.rbx → e.regs.r12.toUInt32=number → cleanup.live e →
    PreparedErrorIOInputs execute owned large fsBase e caller (pc+15) stop rep number path

theorem StatErrorIOInputs.complete
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (fd number : UInt32) (path : UInt64)
    (inputs : StatErrorIOInputs execute owned large fsBase d caller pc stop rep fd number path) :
    runsWith execute stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value number path) 30 ⟨d,pc⟩ := by
  apply inputs.cleanup.continue execute owned fsBase d pc stop fd number 24 _
  intro e hf hbx hn hlive
  have hTail := (inputs.contexts e hf hbx hn hlive).complete execute owned large fsBase e caller
    (pc+15) stop rep number path
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨value,hIO,hRep⟩ := hfinal
  exact ⟨value,hIO.memory_frame hf.memory,hRep⟩

/-- Captured errno survives descriptor cleanup and complete represented error return. -/
structure MmapCleanupErrorIOInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (fd number : UInt32) (path : UInt64)
    where
  cleanup : LocateCloseInputs execute owned fsBase d pc stop fd number
  contexts : ∀ e, OpenLoopFrame owned (savedErrnoData d number) e →
    e.regs.rbx=d.regs.rbx → e.regs.r12.toUInt32=number → cleanup.live e →
    FreeMmapErrorIOInputs execute owned large fsBase e caller (pc+15) stop rep number path

theorem MmapCleanupErrorIOInputs.complete
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (fd number : UInt32) (path : UInt64)
    (inputs : MmapCleanupErrorIOInputs execute owned large fsBase d caller pc stop rep fd number path) :
    runsWith execute stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value number path) 34 ⟨d,pc⟩ := by
  apply inputs.cleanup.continue execute owned fsBase d pc stop fd number 28 _
  intro e hf hbx hn hlive
  have hTail := (inputs.contexts e hf hbx hn hlive).complete execute owned large fsBase e caller
    (pc+15) stop rep number path
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨value,hIO,hRep⟩ := hfinal
  exact ⟨value,hIO.memory_frame hf.memory,hRep⟩

end Mochi.Machine.Mmap
