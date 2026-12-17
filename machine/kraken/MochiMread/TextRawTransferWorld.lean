import MochiMread.TextPackedRawZero

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

def TextRawTransferReady (data : MachineData) (size payload savedRbx savedRbp : UInt64)
    (current : MachineState) : Prop :=
  current.data.dmem=data.dmem ∧ current.data.zmms=data.zmms ∧
  current.data.regs={data.regs with
    rsi := size, rdi := payload, rsp := data.regs.rsp+16+8+8,
    rcx := data.regs.r9, rbx := savedRbx, rbp := savedRbp}

theorem text_raw_transfer_world (data : MachineData) (base : Int64)
    (size payload savedRbx savedRbp : UInt64) (initial : OutputWorld)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (payload.toNat : Int))
    (rbxWord : Mem.loadInt data.dmem (data.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt data.dmem (data.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int)) :
    Eventually textMachine (fun final => final.cpu.pc=base+Int64.ofInt (-1568) ∧
      TextRawTransferReady data size payload savedRbx savedRbp final.cpu ∧ final.world=⟨initial,none⟩)
      ⟨⟨data,base+414⟩,⟨initial,none⟩⟩ := by
  apply text_cpu_block_world (base+Int64.ofInt (-1568))
    (TextRawTransferReady data size payload savedRbx savedRbp) 7 ⟨data,base+414⟩ ⟨initial,none⟩ rfl
  refine text_raw_transfer_exec data base (base+Int64.ofInt (-1568)) size payload savedRbx savedRbp
    0 (TextRawTransferReady data size payload savedRbx savedRbp) code sizeWord pointerWord rbxWord rbpWord ?_ ?_
  · intro offset listed
    apply text_packed_raw_tail_distinct base offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed ⊢
    omega
  · intro current memory vectors registers
    simpa only [runsWith,ite_true] using
      (show TextRawTransferReady data size payload savedRbx savedRbp
        ⟨current,base+Int64.ofInt (-1568)⟩ from ⟨memory,vectors,registers⟩)

theorem text_raw_transfer_safe (data : MachineData) (base : Int64)
    (size payload savedRbx savedRbp : UInt64) (initial : OutputWorld)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (payload.toNat : Int))
    (rbxWord : Mem.loadInt data.dmem (data.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt data.dmem (data.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int)) :
    ∀ steps, safePrefix textMachine (fun final => final.cpu.pc=base+Int64.ofInt (-1568) ∧
      TextRawTransferReady data size payload savedRbx savedRbp final.cpu ∧ final.world=⟨initial,none⟩) steps
      ⟨⟨data,base+414⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_raw_transfer_world data base size payload savedRbx savedRbp initial code sizeWord pointerWord rbxWord rbpWord)

theorem text_raw_transfer_witness (data : MachineData) (base : Int64)
    (size payload savedRbx savedRbp : UInt64) (initial : OutputWorld)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int))
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (payload.toNat : Int))
    (rbxWord : Mem.loadInt data.dmem (data.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt data.dmem (data.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int)) :
    ∃ final : WorldState ProcessWorld, (fun final => final.cpu.pc=base+Int64.ofInt (-1568) ∧
      TextRawTransferReady data size payload savedRbx savedRbp final.cpu ∧ final.world=⟨initial,none⟩) final :=
  text_eventually_witness _ _ (text_raw_transfer_world data base size payload savedRbx savedRbp initial code sizeWord pointerWord rbxWord rbpWord)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_raw_transfer_world
#print axioms Mochi.Machine.Mread.text_raw_transfer_safe
#print axioms Mochi.Machine.Mread.text_raw_transfer_witness
