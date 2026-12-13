import MochiMmap.ClassIOSuccess
import MochiMmap.CloseRuntime

namespace Mochi.Machine.Mmap

/-- Runtime and actual code resources for successful descriptor closure. -/
structure CloseVexInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) where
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
  argsCode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩
  callCode : execute ⟨closeArgsData d,pc+2⟩=stepWith fetchF ⟨closeArgsData d,pc+2⟩
  runtimeCode : execute ⟨nearCallData (closeArgsData d) ((pc+2)+5),entry⟩=
    runtime ⟨nearCallData (closeArgsData d) ((pc+2)+5),entry⟩
  argsBytes : BytesAt d.dmem pc.toBitVec closeArgsBytes
  callBytes : BytesAt d.dmem (pc+2).toBitVec [0xe8,a,b,c,z]
  target : entry=(pc+2)+5+rel32Offset a b c z
  argsDistinct : pc ≠ stop
  callDistinct : pc+2 ≠ stop
  entryDistinct : entry ≠ stop
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData (closeArgsData d) ((pc+2)+5))
  aligned : (nearCallData (closeArgsData d) ((pc+2)+5)).regs.rsp.toNat % 16=8
  descriptor : d.regs.rbx.toUInt32=fd
  contract : LibcCloseContract owned available live fd entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  contexts : ∀ e, OpenLoopFrame owned d e → live e →
    ClassVexInputs execute owned fsBase e caller classPointer mapped size byte (pc+7) stop

/-- The emitted descriptor close and complete class/allocation suffix retain
all original selected caller resources and the exact mapped file bytes. -/
theorem CloseVexInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : CloseVexInputs execute owned fsBase d caller classPointer mapped size byte pc stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      37 ⟨d,pc⟩ := by
  apply close_prepared_call_loaded execute owned inputs.available inputs.live inputs.fd fsBase
    inputs.runtime d pc inputs.entry stop inputs.a inputs.b inputs.c inputs.z inputs.oldCall 34 _
    inputs.argsCode inputs.callCode inputs.runtimeCode inputs.argsBytes inputs.callBytes inputs.target
    inputs.argsDistinct inputs.callDistinct inputs.entryDistinct inputs.slot inputs.ready inputs.aligned
    inputs.descriptor inputs.contract
  intro t hpc hreturned
  obtain ⟨hf,_,hlive⟩ := hreturned.prepared_frame owned inputs.live d ((pc+2)+5) t inputs.separate
  rcases t with ⟨e,nextPC⟩
  have hpc7 : nextPC=pc+7 := by
    simpa only [Int64.add_assoc,show (2+5 : Int64)=7 by decide] using hpc
  subst nextPC
  have hTail := (inputs.contexts e hf hlive).complete execute owned fsBase e caller
    classPointer mapped size byte (pc+7) stop
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨object,hObject⟩ := hfinal
  have hr13 : e.regs.r13=d.regs.r13 := hf.r13
  exact ⟨object,by simpa only [hr13] using hObject.memory_frame hf.memory⟩
/-- Runtime and actual code resources for successful descriptor closure. -/
structure CloseLegacyInputs (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64) where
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
  argsCode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩
  callCode : execute ⟨closeArgsData d,pc+2⟩=stepWith fetchF ⟨closeArgsData d,pc+2⟩
  runtimeCode : execute ⟨nearCallData (closeArgsData d) ((pc+2)+5),entry⟩=
    runtime ⟨nearCallData (closeArgsData d) ((pc+2)+5),entry⟩
  argsBytes : BytesAt d.dmem pc.toBitVec closeArgsBytes
  callBytes : BytesAt d.dmem (pc+2).toBitVec [0xe8,a,b,c,z]
  target : entry=(pc+2)+5+rel32Offset a b c z
  argsDistinct : pc ≠ stop
  callDistinct : pc+2 ≠ stop
  entryDistinct : entry ≠ stop
  slot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  ready : available (nearCallData (closeArgsData d) ((pc+2)+5))
  aligned : (nearCallData (closeArgsData d) ((pc+2)+5)).regs.rsp.toNat % 16=8
  descriptor : d.regs.rbx.toUInt32=fd
  contract : LibcCloseContract owned available live fd entry runtime
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  contexts : ∀ e, OpenLoopFrame owned d e → live e →
    ClassLegacyInputs execute owned fsBase e caller classPointer mapped size byte (pc+7) stop

/-- The emitted descriptor close and complete class/allocation suffix retain
all original selected caller resources and the exact mapped file bytes. -/
theorem CloseLegacyInputs.complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : BitVec 64 → UInt8) (pc stop : Int64)
    (inputs : CloseLegacyInputs execute owned fsBase d caller classPointer mapped size byte pc stop) :
    runsWith execute stop
      (fun final => ∃ object, MappedIOObjectReturn owned d.dmem caller object classPointer d.regs.r13 mapped size byte final)
      39 ⟨d,pc⟩ := by
  apply close_prepared_call_loaded execute owned inputs.available inputs.live inputs.fd fsBase
    inputs.runtime d pc inputs.entry stop inputs.a inputs.b inputs.c inputs.z inputs.oldCall 36 _
    inputs.argsCode inputs.callCode inputs.runtimeCode inputs.argsBytes inputs.callBytes inputs.target
    inputs.argsDistinct inputs.callDistinct inputs.entryDistinct inputs.slot inputs.ready inputs.aligned
    inputs.descriptor inputs.contract
  intro t hpc hreturned
  obtain ⟨hf,_,hlive⟩ := hreturned.prepared_frame owned inputs.live d ((pc+2)+5) t inputs.separate
  rcases t with ⟨e,nextPC⟩
  have hpc7 : nextPC=pc+7 := by
    simpa only [Int64.add_assoc,show (2+5 : Int64)=7 by decide] using hpc
  subst nextPC
  have hTail := (inputs.contexts e hf hlive).complete execute owned fsBase e caller
    classPointer mapped size byte (pc+7) stop
  apply runsWith_post_mono ?_ hTail
  intro final hfinal
  obtain ⟨object,hObject⟩ := hfinal
  have hr13 : e.regs.r13=d.regs.r13 := hf.r13
  exact ⟨object,by simpa only [hr13] using hObject.memory_frame hf.memory⟩

end Mochi.Machine.Mmap
