import MochiMmap.Stack
import MochiMmap.InitStore
import MochiMmap.InitReturn
import MochiMmap.ClassRuntime

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Global publication and the real return preserve the newly registered
class, the exact global pointer and the original selected caller frame. -/
theorem init_publish_loaded (execute : MachineState → Effects) (resources : BitVec 64 → Prop)
    (d : MachineData) (pc slot stop : Int64) (finalizer foreach : UInt64)
    (a b c z : UInt8) (old word : Int)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hreturnCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem (pc+7).toBitVec initReturnBytes →
      execute ⟨e,(pc+7)+.ofNat off⟩ = stepWith fetchF ⟨e,(pc+7)+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0x48,0x89,0x05,a,b,c,z])
    (hcReturn : BytesAt d.dmem (pc+7).toBitVec initReturnBytes)
    (ht : slot = pc+7+rel32Offset a b c z) (hs : pc ≠ stop)
    (hsReturn : ∀ off : Nat, off ∈ [0,4] → (pc+7)+.ofNat off ≠ stop)
    (hslot : Mem.loadInt d.dmem slot.toBitVec 8 = some old)
    (hword : Mem.loadInt d.dmem (d.regs.rsp+8).toBitVec 8 = some word)
    (hreturn : BitVec.ofInt 64 word = stop.toBitVec)
    (hclass : ExternalClassMemory d.dmem d.regs.rax finalizer foreach)
    (hclassOwned : ∀ j, j < 16 → resources (d.regs.rax.toBitVec+BitVec.ofNat 64 j))
    (hcodeOwned : ∀ j, j < initReturnBytes.length → resources ((pc+7).toBitVec+BitVec.ofNat 64 j))
    (hwordOwned : ∀ j, j < 8 → resources ((d.regs.rsp+8).toBitVec+BitVec.ofNat 64 j))
    (hseparate : ∀ p, resources p → ∀ j, j < 8 → p ≠ slot.toBitVec+BitVec.ofNat 64 j) :
    runsWith execute stop
      (fun t => ByteReturn resources { d with regs := { d.regs with rsp := d.regs.rsp+8 } }
          d.regs.rax.toUInt8 t ∧ t.data.regs.rax = d.regs.rax ∧
        Mem.loadInt t.data.dmem slot.toBitVec 8 = some d.regs.rax.toNat ∧
        ExternalClassMemory t.data.dmem d.regs.rax finalizer foreach)
      3 ⟨d,pc⟩ := by
  refine init_store_loaded execute resources d pc slot stop a b c z old 2 _
    hcode hc ht hs hslot hseparate ?_
  intro e hmem hregs hzmms hframe hstored
  have hcE : BytesAt e.dmem (pc+7).toBitVec initReturnBytes :=
    bytesAt_frame hframe hcodeOwned hcReturn
  have hwE : Mem.loadInt e.dmem (e.regs.rsp+8).toBitVec 8 = some word := by
    rw [hregs,loadInt_frame _ 8 hframe hwordOwned]
    exact hword
  have hclassE : ExternalClassMemory e.dmem d.regs.rax finalizer foreach :=
    hclass.frame (fun j hj => hframe _ (hclassOwned j hj))
  refine runsWith_post_mono ?_
    (init_return_loaded execute e (pc+7) stop word hreturnCode hcE hsReturn hwE hreturn)
  intro t hresult
  rcases hresult with ⟨hax,hm,hv,hsp,hbx,hbp,h12,h13,h14,h15⟩
  have ha : t.data.regs.rax = d.regs.rax := hax.trans (congrArg Reg64s.rax hregs)
  refine ⟨?_,ha,?_,?_⟩
  · refine ⟨congrArg UInt64.toUInt8 ha,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro p hp
      rw [hm]
      exact hframe p hp
    · simpa only [hregs] using hsp
    · simpa only [hregs] using hbx
    · simpa only [hregs] using hbp
    · simpa only [hregs] using h12
    · simpa only [hregs] using h13
    · simpa only [hregs] using h14
    · simpa only [hregs] using h15
  · rw [hm]
    exact hstored
  · rw [hm]
    exact hclassE

end Mochi.Machine.Mmap
