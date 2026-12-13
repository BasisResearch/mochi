import MochiMmap.ReleaseCall
import MochiMmap.CanaryBase
import MochiMmap.U8At
import MochiMmap.OpenLoopFrame

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The constructor's actual free CALL uses the existing standard allocator
release contract and exact pointer, retaining the saved errno and caller. -/
theorem free_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (freed : UInt64 → MachineState → Prop) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩=runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry=pc+5+rel32Offset a b c z) (hsCall : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8)
    (hcontract : FreeContract owned available freed entry runtime)
    (cont : ∀ t : MachineState, t.pc=pc+5 →
      ByteReturn owned (nearCallData d (pc+5)) t.data.regs.rax.toUInt8 t → freed d.regs.rdi t →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  refine near_call_continue execute d pc entry stop a b c z oldCall (fuel+1) post
    hcode hc ht hsCall hslot ?_
  apply runsWith_summary hsEntry
  rw [hruntime]
  obtain ⟨word,hword,hreturn⟩ := nearCallData_returnPC d (pc+5)
  apply effects_all_mono _ _ _ ?_ (hcontract (nearCallData d (pc+5)) (pc+5) word havailable halign hword hreturn)
  intro t htResult
  exact cont t htResult.1 htResult.2.1 htResult.2.2

def errorFreeArgsBytes : List UInt8 := [0x4c,0x89,0xef]

def errorFreeArgsData (d : MachineData) : MachineData :=
  {d with regs := {d.regs with rdi := d.regs.r13}}

theorem error_free_args_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec errorFreeArgsBytes) :
    fetchG fsBase mem pc=some ⟨3,plain .W64 (.mov (reg .rdi .W64) (operand .r13 .W64))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem error_free_args_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec errorFreeArgsBytes) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel ⟨errorFreeArgsData d,pc+3⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (error_free_args_fetch fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  exact cont

theorem error_free_prepared_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (freed : UInt64 → MachineState → Prop) (fsBase : BitVec 64) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hargs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcall : execute ⟨errorFreeArgsData d,pc+3⟩=stepWith fetchF ⟨errorFreeArgsData d,pc+3⟩)
    (hruntime : execute ⟨nearCallData (errorFreeArgsData d) ((pc+3)+5),entry⟩=
      runtime ⟨nearCallData (errorFreeArgsData d) ((pc+3)+5),entry⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec errorFreeArgsBytes)
    (hcCall : BytesAt d.dmem (pc+3).toBitVec [0xe8,a,b,c,z])
    (ht : entry=((pc+3)+5)+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+3 ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCall)
    (havailable : available (nearCallData (errorFreeArgsData d) ((pc+3)+5)))
    (halign : (nearCallData (errorFreeArgsData d) ((pc+3)+5)).regs.rsp.toNat % 16=8)
    (hcontract : FreeContract owned available freed entry runtime)
    (cont : ∀ t : MachineState, t.pc=(pc+3)+5 →
      ByteReturn owned (nearCallData (errorFreeArgsData d) ((pc+3)+5)) t.data.regs.rax.toUInt8 t →
      freed d.regs.r13 t → runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  apply error_free_args_loaded execute fsBase d pc stop (fuel+2) post hargs hcArgs hsArgs
  exact free_call_loaded execute owned available freed runtime (errorFreeArgsData d) (pc+3) entry stop
    a b c z oldCall fuel post hcall hruntime hcCall ht hsCall hsEntry hslot havailable halign hcontract cont

/-- The native map pointer is released and the saved errno survives in R12D. -/
theorem error_free_return_frame (owned : BitVec 64 → Prop) (d : MachineData)
    (ret : Int64) (t : MachineState)
    (h : ByteReturn owned (nearCallData (errorFreeArgsData d) ret) t.data.regs.rax.toUInt8 t)
    (hSeparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    OpenLoopFrame owned d t.data ∧ t.data.regs.rbx=d.regs.rbx := by
  have hf := ByteReturn.nearLoopFrame owned (errorFreeArgsData d) ret _ t h hSeparate
  exact ⟨⟨hf.memory,hf.stack,hf.path,hf.r12,hf.r13,hf.r14,hf.r15⟩,h.rbx⟩

end Mochi.Machine.Mmap
