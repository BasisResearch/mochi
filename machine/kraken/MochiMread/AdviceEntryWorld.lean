import MochiMread.AdviceEntry
import MochiMread.PutSliceSmallEntered

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The original native entry reaches either genuine tick branch with its exact existing checkpoint. -/
theorem put_slice_dispatch_entry_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (counter : UInt64) (world : OutputWorld)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (counterOwned : ∀ index, index<8 → owned ((base+2119552).toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (small : data.regs.rcx.toNat≤262143) :
    Eventually adviceMachine
      (fun final => final.cpu.pc=base+(if (data.regs.rcx+counter).toNat≤262143 then 235 else 153) ∧
        PutSliceSmallEntered data base counter final.cpu.data ∧ final.world=⟨world,none⟩)
      ⟨⟨data,base⟩,⟨world,none⟩⟩ := by
  let target : Int64 := if (data.regs.rcx+counter).toNat≤262143 then 235 else 153
  let post := fun state : MachineState => PutSliceSmallEntered data base counter state.data
  have native : runsWith (optionalCpuEngine errorCpu) (base+target) post 18 ⟨data,base⟩ := by
    apply put_slice_dispatch_entry_exec owned data base (base+target) counter 0 post code
      codeOwned counterOwned separate slots
    · intro offset member
      have bounded : offset<153 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      have possible : target=235 ∨ target=153 := by
        dsimp [target]
        split <;> simp
      rcases possible with skipped | active
      · rw [skipped]
        exact relative_pc_ne base offset 235 (by omega) (by decide) (by omega)
      · rw [active]
        exact relative_pc_ne base offset 153 (by omega) (by decide) (by omega)
    · exact counterWord
    · exact lengthBound
    · exact offsetBound
    · exact small
    · intro current memory vectors registers
      exact runsWith_stop (optionalCpuEngine errorCpu) (base+target) post 0
        ⟨current,base+target⟩ rfl ⟨memory,vectors,registers⟩
  exact advice_cpu_block_world (base+target) post 18 ⟨data,base⟩ ⟨world,none⟩ rfl native

end Mochi.Machine.Mread
