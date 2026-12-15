import MochiMread.PutSliceSmallCopiedCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The whole positive no-flush/no-advice slice executes its real entry, complete byte loop and caller return from original RAM. -/
theorem put_slice_small_complete_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter) :
    Eventually errorMachine (fun final => final.cpu.pc=stop ∧
      PutSliceSmallReturn retained data base bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entry := error_cpu_block_world (base+235)
    (fun state => PutSliceSmallEntered data base counter state.data) 18 ⟨data,base⟩ ⟨initial,none⟩ rfl
    inputs.entry_exec
  apply eventually_trans errorMachine _ _ _ entry
  rintro ⟨⟨enteredData,pc⟩,world⟩ ⟨position,entered,sameWorld⟩
  change pc=base+235 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have body := error_cpu_block_world (base+631)
    (fun final => ∃ copied, PutSliceSmallCopy owned data enteredData base bytes pending copied final.data)
    (21+5*enteredData.regs.r9.toNat) ⟨enteredData,base+235⟩ ⟨initial,none⟩ rfl
    (entered.body_exec inputs)
  apply eventually_trans errorMachine _ _ _ body
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,⟨copied,copy⟩,sameWorld⟩
  change pc=base+631 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have buffered := copy.buffered inputs entered
  have returned := buffered.epilogue_exec inputs (copy.current_code inputs entered)
  exact error_cpu_block_world stop (PutSliceSmallReturn retained data base bytes pending counter)
    5 ⟨current,base+631⟩ ⟨initial,none⟩ rfl returned

/-- Every finite native prefix of every admitted positive fitting slice is safe through the complete caller return. -/
theorem put_slice_small_complete_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter) :
    ∀ steps, safePrefix errorMachine (fun final => final.cpu.pc=stop ∧
      PutSliceSmallReturn retained data base bytes pending counter final.cpu ∧
      final.world=⟨initial,none⟩) steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_small_complete_world retained owned data base stop bytes pending counter initial inputs)

/-- Every admitted positive fitting slice has an inhabited complete native caller return. -/
theorem put_slice_small_complete_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceSmallInputs retained owned data base stop bytes pending counter) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=stop ∧
      PutSliceSmallReturn retained data base bytes pending counter final.cpu ∧ final.world=⟨initial,none⟩ :=
  error_eventually_witness _ _
    (put_slice_small_complete_world retained owned data base stop bytes pending counter initial inputs)

end Mochi.Machine.Mread
