import MochiMmap.ErrorFootprint
import MochiMmap.ErrorDecodeCall

namespace Mochi.Machine.Mmap

/-- Actual decoder/publication resources and the represented error's live footprint. -/
structure DecodeErrorIOInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    where
  available : MachineData → Prop
  live : MachineData → Prop
  runtime : MachineState → Effects
  entry : Int64
  a : UInt8
  b : UInt8
  c : UInt8
  z : UInt8
  oldCall : Int
  hcall : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩
  hruntime : execute ⟨nearCallData d (pc+5),entry⟩=runtime ⟨nearCallData d (pc+5),entry⟩
  hmove : ∀ e : MachineData, BytesAt e.dmem (pc+5).toBitVec errorObjectMoveBytes →
      execute ⟨e,pc+5⟩=stepWith (fetchG fsBase) ⟨e,pc+5⟩
  hcCall : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z]
  hcMove : BytesAt d.dmem (pc+5).toBitVec errorObjectMoveBytes
  hMoveOwned : ∀ i, i < errorObjectMoveBytes.length →
      owned ((pc+5).toBitVec+BitVec.ofNat 64 i)
  hSeparate : ∀ p, owned p → ∀ i, i < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i
  ht : entry=pc+5+rel32Offset a b c z
  hsCall : pc ≠ stop
  hsEntry : entry ≠ stop
  hsMove : pc+5 ≠ stop
  hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall
  havailable : available (nearCallData d (pc+5))
  halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8
  hnumber : d.regs.rdi.toUInt32=number
  hpath : d.regs.rsi=path
  hcontract : DecodeErrorContract owned available live (ErrorWithFootprint rep (d.regs.rsp.toBitVec-8#64)) number path entry runtime
  hLiveFrame : ∀ before after : MachineData, after.dmem=before.dmem →
      after.regs.rsp=before.regs.rsp → live before → live after
  contexts : ∀ e, OpenLoopFrame owned d e →
    ErrorWithFootprint rep (d.regs.rsp.toBitVec-8#64) e.dmem e.regs.rbx number path → live e →
    ∀ roots : BitVec 64 → Prop,
      (∀ p, roots p → ∀ i, i < 8 → p ≠ e.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) →
      ErrorHeartbeatInputs execute (fun p => owned p ∨ roots p) large fsBase e caller stop (pc+8)

/-- The actual decoder CALL, publication and complete error IO return retain
the original caller frame and the native logical error representation. -/
theorem DecodeErrorIOInputs.complete
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (inputs : DecodeErrorIOInputs execute owned large fsBase d caller pc stop rep number path) :
    runsWith execute stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value number path) 22 ⟨d,pc⟩ := by
  apply decode_error_call_published_loaded
    execute owned inputs.available inputs.live
    (ErrorWithFootprint rep (d.regs.rsp.toBitVec-8#64)) number path fsBase
    inputs.runtime d pc inputs.entry
    stop inputs.a inputs.b inputs.c
    inputs.z inputs.oldCall 19 _
    inputs.hcall inputs.hruntime inputs.hmove inputs.hcCall
    inputs.hcMove inputs.hMoveOwned inputs.hSeparate inputs.ht
    inputs.hsCall inputs.hsEntry inputs.hsMove inputs.hslot
    inputs.havailable inputs.halign inputs.hnumber inputs.hpath
    inputs.hcontract inputs.hLiveFrame
  intro e hFrame hError hlive
  have hErrorLocal : ErrorWithFootprint rep (e.regs.rsp.toBitVec-8#64)
      e.dmem e.regs.rbx number path := by
    simpa only [hFrame.stack] using hError
  have hRun := error_footprint_io_loaded execute owned large fsBase e caller stop (pc+8)
    rep number path hErrorLocal (inputs.contexts e hFrame hError hlive)
  apply runsWith_post_mono ?_ hRun
  intro final hfinal
  exact ⟨e.regs.rbx,hfinal.1.memory_frame hFrame.memory,hfinal.2⟩



end Mochi.Machine.Mmap
