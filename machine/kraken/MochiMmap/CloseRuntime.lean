import MochiMmap.ByteReturn
import MochiMmap.NearCall
import MochiMmap.CanaryBase
import MochiMmap.U8At
import MochiMmap.OpenLoopFrame

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Supplied finite Linux libc close effects retain the ordinary System V
caller frame. The live postcondition carries the thread resources and
external descriptor effects after the call. The C caller ignores its int result. -/
structure LibcCloseReturn (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (d : MachineData) (t : MachineState) : Prop
    extends ByteReturn owned d t.data.regs.rax.toUInt8 t where
  live : live t.data

/-- Availability supplies the valid descriptor, finite libc/kernel execution,
ordinary errno/return-stack RAM and the supplied external descriptor effects. -/
def LibcCloseContract (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (fd : UInt32) (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int), available d →
    d.regs.rsp.toNat % 16 = 8 → d.regs.rdi.toUInt32=fd →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word=ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc=ret ∧ LibcCloseReturn owned live d t)

theorem close_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop) (fd : UInt32)
    (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩=runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry=pc+5+rel32Offset a b c z) (hs : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8)
    (hfd : d.regs.rdi.toUInt32=fd)
    (hcontract : LibcCloseContract owned available live fd entry runtime)
    (cont : ∀ t : MachineState, t.pc=pc+5 → LibcCloseReturn owned live (nearCallData d (pc+5)) t →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  refine near_call_continue execute d pc entry stop a b c z oldCall (fuel+1) post
    hcode hc ht hs hslot ?_
  apply runsWith_summary hsEntry
  rw [hruntime]
  obtain ⟨word,hword,hreturn⟩ := nearCallData_returnPC d (pc+5)
  apply effects_all_mono _ _ _ ?_
    (hcontract (nearCallData d (pc+5)) (pc+5) word havailable halign hfd hword hreturn)
  intro t htResult
  exact cont t htResult.1 htResult.2

def closeArgsBytes : List UInt8 := [0x89,0xdf]

def closeArgsData (d : MachineData) : MachineData :=
  {d with regs := {d.regs with rdi := .ofBitVec ((d.regs.rbx.toBitVec.take 32).zeroExtend 64)}}

theorem close_args_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec closeArgsBytes) :
    fetchG fsBase mem pc=some ⟨2,plain .W32 (.mov (reg .rdi .W32) (operand .rbx .W32))⟩ := by
  simpa only [fetchG,show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (decodeG fsBase) hc 0 (by decide) (by rfl)

theorem close_args_fd (d : MachineData) : (closeArgsData d).regs.rdi.toUInt32=d.regs.rbx.toUInt32 := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [closeArgsData,UInt64.toBitVec_toUInt32,BitVec.take,hi]

theorem close_args_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec closeArgsBytes) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel ⟨closeArgsData d,pc+2⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (close_args_fetch fsBase pc hc) ?_
  simp only [Encoding.plain]
  simp_mmap_at
  exact cont

/-- Descriptor preparation, the fetched CALL and the supplied libc effects
compose through the complete saved return word in three steps. -/
theorem close_prepared_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop) (fd : UInt32)
    (fsBase : BitVec 64) (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcodeArgs : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hcodeCall : execute ⟨closeArgsData d,pc+2⟩=stepWith fetchF ⟨closeArgsData d,pc+2⟩)
    (hruntime : execute ⟨nearCallData (closeArgsData d) ((pc+2)+5),entry⟩=
      runtime ⟨nearCallData (closeArgsData d) ((pc+2)+5),entry⟩)
    (hcArgs : BytesAt d.dmem pc.toBitVec closeArgsBytes)
    (hcCall : BytesAt d.dmem (pc+2).toBitVec [0xe8,a,b,c,z])
    (ht : entry=(pc+2)+5+rel32Offset a b c z)
    (hsArgs : pc ≠ stop) (hsCall : pc+2 ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (havailable : available (nearCallData (closeArgsData d) ((pc+2)+5)))
    (halign : (nearCallData (closeArgsData d) ((pc+2)+5)).regs.rsp.toNat % 16=8)
    (hfd : d.regs.rbx.toUInt32=fd)
    (hcontract : LibcCloseContract owned available live fd entry runtime)
    (cont : ∀ t : MachineState, t.pc=(pc+2)+5 →
      LibcCloseReturn owned live (nearCallData (closeArgsData d) ((pc+2)+5)) t →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+3) ⟨d,pc⟩ := by
  refine close_args_loaded execute fsBase d pc stop (fuel+2) post hcodeArgs hcArgs hsArgs ?_
  refine close_call_loaded execute owned available live fd runtime (closeArgsData d) (pc+2) entry stop
    a b c z oldCall fuel post hcodeCall hruntime hcCall ht hsCall hsEntry hslot havailable halign ?_ hcontract cont
  exact (close_args_fd d).trans hfd

theorem close_args_frame (owned : BitVec 64 → Prop) (d : MachineData) :
    OpenLoopFrame owned d (closeArgsData d) :=
  ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The complete prepared close return retains the original caller-selected
RAM, descriptor register, saved registers and exact stack pointer. -/
theorem LibcCloseReturn.prepared_frame (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (d : MachineData) (ret : Int64) (t : MachineState)
    (h : LibcCloseReturn owned live (nearCallData (closeArgsData d) ret) t)
    (hseparate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i) :
    OpenLoopFrame owned d t.data ∧ t.data.regs.rbx=d.regs.rbx ∧ live t.data := by
  refine ⟨(close_args_frame owned d).trans ?_,?_,h.live⟩
  · exact ByteReturn.nearLoopFrame owned (closeArgsData d) ret _ t h.toByteReturn hseparate
  · simpa only [nearCallData,eqCallData,closeArgsData] using h.toByteReturn.rbx

end Mochi.Machine.Mmap
