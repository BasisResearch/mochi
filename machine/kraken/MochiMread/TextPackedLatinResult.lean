import MochiMread.TextLatinOwnerRestriction
import MochiMread.TextPackedWholeFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def TextPackedLatinResult (retained : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (origin : UInt64) (bytes : ByteArray) (initial : OutputWorld) (pending : ByteArray)
    (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=stop ∧ final.world.output.stderr=initial.stderr ∧
    ∃ remaining : ByteArray,
      TextLatinCursor retained {data with regs := {data.regs with rsp := data.regs.rsp+8}}
        base origin bytes bytes.size remaining final ∧
      final.world.output.stdout.toList ++ remaining.toList=
        (initial.stdout.toList ++ pending.toList) ++ (Mochi.Disk.R2.Read.latin1 bytes).toList) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ rest : List UInt8, final.world.output.stdout.toList ++ rest=
      (initial.stdout.toList ++ pending.toList) ++ (Mochi.Disk.R2.Read.latin1 bytes).toList)

theorem text_packed_return_stack (data : MachineData) :
    (textPackedWordsData (textPrologueData data)).regs.rsp+16+8+8+8=data.regs.rsp+8 := by
  change (data.regs.rsp-8-8-16)+16+8+8+8=data.regs.rsp+8
  simp only [UInt64.sub_add_cancel]

theorem TextPackedLatinReady.returnFrame {retained : BitVec 64 → Prop} {data current : MachineData}
    {tables : Mochi.Disk.R2.Read.T} {pc : Int64}
    (ready : TextPackedLatinReady data tables ⟨current,pc⟩)
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index) :
    StringFrame retained
      {data with regs := {data.regs with rsp := data.regs.rsp+8}}
      {current with regs := {current.regs with
        rsp := current.regs.rsp+16+8+8+8,rbx := data.regs.rbx,rbp := data.regs.rbp}} := by
  have registers : current.regs=(textPackedWordsData (textPrologueData data)).regs := ready.registers
  refine ⟨⟨rfl,ready.vectors,?_,rfl,rfl,?_,?_,?_,?_⟩,?_⟩
  · change current.regs.rsp+16+8+8+8=data.regs.rsp+8
    rw [registers,text_packed_return_stack]
  · rw [registers]
    rfl
  · rw [registers]
    rfl
  · rw [registers]
    rfl
  · rw [registers]
    rfl
  · intro address member
    rw [ready.memory]
    exact text_packed_entry_frame retained data savesSeparate localsSeparate address member

/-- The complete span contract restores the actual original caller and retains its declared bytes. -/
theorem TextLatinCompleteResult.packedEntry {retained : BitVec 64 → Prop} {data current : MachineData}
    {tables : Mochi.Disk.R2.Read.T} {pc base stop : Int64} {origin : UInt64}
    {bytes pending : ByteArray} {initial : OutputWorld} {final : WorldState ProcessWorld}
    (ready : TextPackedLatinReady data tables ⟨current,pc⟩)
    (savesSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[8,16] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (localsSeparate : ∀ address, retained address → ∀ offset : Nat, offset∈[0,8] →
      ∀ index, index<8 → address≠(textPrologueData data).regs.rsp.toBitVec+
        BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (result : TextLatinCompleteResult
      (textSavedOwner retained (textPrologueData data).regs.rsp) current base stop origin bytes initial pending
      data.regs.rbx data.regs.rbp final) :
    TextPackedLatinResult retained data base stop origin bytes initial pending final := by
  have kept := result.restrict (text_saved_owner_retained retained (textPrologueData data).regs.rsp)
  rcases kept with success | failed
  · obtain ⟨position,stderr,remaining,cursor,output⟩ := success
    exact Or.inl ⟨position,stderr,remaining,cursor.rebase (ready.returnFrame savesSeparate localsSeparate),output⟩
  · exact Or.inr failed

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_packed_return_stack
#print axioms Mochi.Machine.Mread.TextPackedLatinReady.returnFrame
#print axioms Mochi.Machine.Mread.TextLatinCompleteResult.packedEntry
