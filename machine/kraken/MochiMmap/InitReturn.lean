import MochiMmap.InitCode
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The real stack restoration and RET preserve the class pointer and the
complete caller frame while returning through every saved return-word bit. -/
theorem init_return_loaded (execute : MachineState → Effects) (d : MachineData)
    (pc stop : Int64) (word : Int)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4] →
      BytesAt e.dmem pc.toBitVec initReturnBytes →
      execute ⟨e,pc+.ofNat off⟩ = stepWith fetchF ⟨e,pc+.ofNat off⟩)
    (hc : BytesAt d.dmem pc.toBitVec initReturnBytes)
    (hs : ∀ off : Nat, off ∈ [0,4] → pc+.ofNat off ≠ stop)
    (hword : Mem.loadInt d.dmem (d.regs.rsp+8).toBitVec 8 = some word)
    (hreturn : BitVec.ofInt 64 word = stop.toBitVec) :
    runsWith execute stop
      (U8Result { d with regs := { d.regs with rsp := d.regs.rsp+8 } } d.regs.rax)
      2 ⟨d,pc⟩ := by
  have h0 : pc ≠ stop := by simpa using hs 0 (by decide)
  have hc0 : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  have hload : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some word := by
    simpa only [UInt64.toBitVec_add,show (8:UInt64).toBitVec=8#64 by rfl] using hword
  have hpc : Int64.ofInt word = stop := by
    change Int64.ofBitVec (BitVec.ofInt 64 word) = stop
    rw [hreturn,Int64.ofBitVec_toBitVec]
  refine runsWith_step hc0 h0 (by simpa using init_return_fetch_0 pc hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide)) (init_return_fetch_4 pc hc) ?_
  simp_mmap_at
  simp [hload,hpc,Effects.All,runsWith,U8Result,BitVec.add_comm]

end Mochi.Machine.Mmap
