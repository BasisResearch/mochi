import MochiMmap.ByteReturn
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap

/-- A finite libc mmap result preserves selected caller resources. Success
provides ordinary RAM for the descriptor's supplied byte model. Failure
returns all bits of MAP_FAILED and a positive Linux errno. -/
structure LibcMmapReturn (owned : BitVec 64 → Prop) (live : MachineData → Prop)
    (errnoAddress : UInt64) (bytes : ByteArray) (d : MachineData) (t : MachineState) : Prop where
  frame : ByteReturn owned d t.data.regs.rax.toUInt8 t
  live : live t.data
  outcome :
    (t.data.regs.rax.toBitVec = 0xffffffffffffffff#64 ∧
      ∃ number : UInt32, 0 < number.toNat ∧ number.toNat < 2^31 ∧
        Mem.loadInt t.data.dmem errnoAddress.toBitVec 4 = some (number.toNat : Int)) ∨
    (t.data.regs.rax.toBitVec ≠ 0xffffffffffffffff#64 ∧
      (∀ i : Nat, i < bytes.size → Mem.loadInt t.data.dmem
        (t.data.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 = some ((bytes[i]?.getD 0).toNat : Int)) ∧
      ∀ p, owned p → ∀ i : Nat, i < bytes.size →
        p ≠ t.data.regs.rax.toBitVec+BitVec.ofNat 64 i)

/-- The supplied Linux libc contract associates fd with the exact file byte
model and requested length. Availability supplies finite runtime/kernel
behavior, a stable file snapshot and ordinary errno/return-stack resources.
The proven C instructions supply all six actual libc ABI arguments. -/
def LibcMmapContract (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (errnoAddress : UInt64) (bytes : ByteArray) (fd : UInt32) (entry : Int64)
    (runtime : MachineState → Effects) : Prop :=
  ∀ (d : MachineData) (ret : Int64) (word : Int), available d →
    d.regs.rsp.toNat % 16 = 8 →
    d.regs.rdi = 0 → d.regs.rsi.toNat = bytes.size →
    d.regs.rdx = 1 → d.regs.rcx = 1 → d.regs.r8.toUInt32 = fd → d.regs.r9 = 0 →
    Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word →
    BitVec.ofInt 64 word = ret.toBitVec →
    (runtime ⟨d,entry⟩).All (fun t => t.pc = ret ∧
      LibcMmapReturn owned live errnoAddress bytes d t)

/-- The actual mmap CALL and complete supplied standard effects compose
through the saved address while retaining the exact byte-model outcome. -/
theorem mmap_call_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available live : MachineData → Prop)
    (errnoAddress : UInt64) (bytes : ByteArray) (fd : UInt32) (runtime : MachineState → Effects)
    (d : MachineData) (pc entry stop : Int64) (a b c z : UInt8) (oldCall : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hruntime : execute ⟨nearCallData d (pc+5),entry⟩ = runtime ⟨nearCallData d (pc+5),entry⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,z])
    (ht : entry = pc+5+rel32Offset a b c z) (hs : pc ≠ stop) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (havailable : available (nearCallData d (pc+5)))
    (halign : (nearCallData d (pc+5)).regs.rsp.toNat % 16 = 8)
    (haddress : d.regs.rdi = 0) (hsize : d.regs.rsi.toNat = bytes.size)
    (hprot : d.regs.rdx = 1) (hflags : d.regs.rcx = 1)
    (hfd : d.regs.r8.toUInt32 = fd) (hoffset : d.regs.r9 = 0)
    (hcontract : LibcMmapContract owned available live errnoAddress bytes fd entry runtime)
    (cont : ∀ t : MachineState, t.pc = pc+5 →
      LibcMmapReturn owned live errnoAddress bytes (nearCallData d (pc+5)) t →
      runsWith execute stop post fuel t) :
    runsWith execute stop post (fuel+2) ⟨d,pc⟩ := by
  refine near_call_continue execute d pc entry stop a b c z oldCall (fuel+1) post
    hcode hc ht hs hslot ?_
  apply runsWith_summary hsEntry
  rw [hruntime]
  obtain ⟨word,hword,hreturn⟩ := nearCallData_returnPC d (pc+5)
  apply effects_all_mono _ _ _ ?_
    (hcontract (nearCallData d (pc+5)) (pc+5) word havailable halign
      haddress hsize hprot hflags hfd hoffset hword hreturn)
  intro t htResult
  exact cont t htResult.1 htResult.2

end Mochi.Machine.Mmap
