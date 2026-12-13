import MochiMmap.ByteReturn
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap

/-- The supplied Linux x86-64 fstat ABI places the signed 64-bit file size
forty-eight bytes into the caller's writable stat buffer. The file model and
nonnegative size are supplied by the OS availability predicate. -/
structure FstatReturn (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (errnoAddress size : UInt64) (d : MachineData) (t : MachineState) : Prop where
  frame : ByteReturn owned d t.data.regs.rax.toUInt8 t
  live : live t.data
  outcome :
    (t.data.regs.rax.toBitVec.take 32 = 0#32 ∧
      Mem.loadInt t.data.dmem (d.regs.rsi.toBitVec+48#64) 8 = some (size.toNat : Int)) ∨
    (t.data.regs.rax.toBitVec.take 32 = 0xffffffff#32 ∧
      ∃ number : UInt32, 0 < number.toNat ∧ number.toNat < 2^31 ∧
        Mem.loadInt t.data.dmem errnoAddress.toBitVec 4 = some (number.toNat : Int))

/-- The standard finite fstat effect preserves selected resources outside
its stat/errno destinations. Availability supplies the descriptor's file,
the writable 144-byte Linux stat buffer and ordinary thread/return-stack RAM. -/
def FstatContract (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (errnoAddress size : UInt64) (fd : UInt32) (entry : Int64)
    (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int), available d →
    d.regs.rsp.toNat % 16 = 8 → d.regs.rdi.toUInt32 = fd →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧
      FstatReturn owned live errnoAddress size d t)

/-- The actual fstat CALL and complete supplied standard-runtime effects
compose in two steps through the complete saved return word. -/
theorem fstat_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (errnoAddress size : UInt64) (fd : UInt32) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩ = runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry = pc+5+rel32Offset a b c z) (hs : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (hfd : (nearCallData d (pc+5)).regs.rdi.toUInt32 = fd)
    (hcontract : FstatContract owned available live errnoAddress size fd entry runtime)
    (cont : ∀ t : MachineState, t.pc = pc+5 →
      FstatReturn owned live errnoAddress size (nearCallData d (pc+5)) t →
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

end Mochi.Machine.Mmap
