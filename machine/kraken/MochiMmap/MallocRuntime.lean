import MochiMmap.AllocRuntime
import MochiMmap.ByteReturn
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap

/-- Finite standard malloc may return null. Every nonnull result supplies
the existing raw allocation contract and ordinary eight-byte alignment. -/
structure MallocReturn (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (d : MachineData) (t : MachineState) : Prop
    extends ByteReturn owned d t.data.regs.rax.toUInt8 t where
  live : live t.data
  allocation : t.data.regs.rax ≠ 0 → AllocReturn owned d t
  aligned : t.data.regs.rax ≠ 0 → t.data.regs.rax.toNat % 8 = 0

/-- The supplied C malloc effect covers both null and successful results.
Availability supplies the requested byte count, runtime and return-stack RAM. -/
def MallocContract (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int), available d →
    d.regs.rsp.toNat % 16 = 8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧ MallocReturn owned live d t)

/-- The actual C malloc CALL and its supplied standard effects compose in
two steps through all bits of the saved return address. -/
theorem malloc_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (pc entry stop : Int64)
    (a b c z : UInt8) (oldCall : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩ = runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry = pc+5+rel32Offset a b c z) (hs : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (hcontract : MallocContract owned available live entry runtime)
    (cont : ∀ t : MachineState, t.pc = pc+5 → MallocReturn owned live (nearCallData d (pc+5)) t →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  refine near_call_continue execute d pc entry stop a b c z oldCall (fuel+1) post
    hcode hc ht hs hslot ?_
  apply runsWith_summary hsEntry
  rw [hruntime]
  obtain ⟨word,hword,hreturn⟩ := nearCallData_returnPC d (pc+5)
  apply effects_all_mono _ _ _ ?_
    (hcontract (nearCallData d (pc+5)) (pc+5) word havailable halign hword hreturn)
  intro t htResult
  exact cont t htResult.1 htResult.2

end Mochi.Machine.Mmap
