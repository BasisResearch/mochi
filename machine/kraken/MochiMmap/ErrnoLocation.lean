import MochiMmap.ByteReturn
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap

/-- The thread-local errno locator returns its complete pointer and preserves
the selected caller resources, return frame and ambient live RAM. -/
structure ErrnoLocationReturn (owned : BitVec 64 → Prop)
    (available : MachineData → Prop) (errnoAddress : UInt64)
    (d : MachineData) (t : MachineState) : Prop where
  frame : ByteReturn owned d t.data.regs.rax.toUInt8 t
  pointer : t.data.regs.rax = errnoAddress
  live : available t.data

/-- The standard libc locator has a finite successful ordinary-TLS return.
The supplied available predicate tracks the caller's live thread/stack RAM. -/
def ErrnoLocationContract (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (errnoAddress : UInt64) (entry : Int64) (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int), available d →
    d.regs.rsp.toNat % 16 = 8 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧
      ErrnoLocationReturn owned available errnoAddress d t)

/-- The actual CALL and complete supplied errno-location effects compose in
two instruction/summary steps with the entire saved return address. -/
theorem errno_location_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (errnoAddress : UInt64) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩ = runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry = pc+5+rel32Offset a b c z) (hs : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (hcontract : ErrnoLocationContract owned available errnoAddress entry runtime)
    (cont : ∀ t : MachineState, t.pc = pc+5 →
      ErrnoLocationReturn owned available errnoAddress (nearCallData d (pc+5)) t →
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
