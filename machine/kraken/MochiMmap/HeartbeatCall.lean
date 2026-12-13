import MochiMmap.ByteReturn
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap

/-- The supplied heartbeat returns finitely with the System V frame and live
caller resources. Its RAX value is unconstrained. Availability includes a
normal runtime return and readable aligned return-stack RAM. -/
def HeartbeatContract (owned : BitVec 64 → Prop) (live available : MachineData → Prop)
    (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int),
    available d → d.regs.rsp.toNat % 16=8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some word →
    BitVec.ofInt 64 word=ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc=ret ∧
      ByteReturn owned d t.data.regs.rax.toUInt8 t ∧ live t.data)

/-- The actual fetched CALL and supplied heartbeat effects retain selected
caller RAM and every callee-saved register in two steps. -/
theorem heartbeat_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (live available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCallSlot : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩=runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry=pc+5+rel32Offset a b c z)
    (hsCall : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8=some oldCallSlot)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16=8)
    (hcontract : HeartbeatContract owned live available entry runtime)
    (cont : ∀ t : MachineState, t.pc=pc+5 →
      ByteReturn owned (nearCallData d (pc+5)) t.data.regs.rax.toUInt8 t → live t.data →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  refine near_call_continue execute d pc entry stop a b c z oldCallSlot (fuel+1) post
    hcode hc ht hsCall hslot ?_
  apply runsWith_summary hsEntry
  rw [hruntime]
  obtain ⟨word,hword,hreturnPC⟩ := nearCallData_returnPC d (pc+5)
  have hcall := hcontract (nearCallData d (pc+5)) (pc+5) word havailable halign hword hreturnPC
  apply effects_all_mono _ _ _ ?_ hcall
  intro t ht
  exact cont t ht.1 ht.2.1 ht.2.2

end Mochi.Machine.Mmap
