import MochiMread.NumberFinish

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The whole 270-byte native helper prints every UInt64 through its actual entry, digit, write and return loops. -/
theorem put_number_world (callerOwned generationOwned outputOwned : BitVec 64 → Prop)
    (caller : MachineData) (base stop : Int64) (payload : ByteArray) (output : OutputWorld)
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop payload) :
    Eventually numberMachine
      (NumberResult callerOwned caller base stop output.stderr
        (output.stdout.toList++payload.toList++(toString caller.regs.rdi.toNat).toUTF8.toList))
      ⟨⟨caller,base⟩,⟨output,none⟩⟩ := by
  let text := (toString caller.regs.rdi.toNat).toUTF8.toList
  let expected := output.stdout.toList++payload.toList++text
  have entered := put_number_entry_world callerOwned generationOwned outputOwned caller base stop payload
    resources ⟨output,none⟩ rfl
  apply eventually_trans numberMachine _ _ _ entered
  rintro ⟨⟨entryData,pc⟩,world⟩ ⟨position,sameWorld,entry⟩
  dsimp only at position sameWorld entry
  subst pc
  subst world
  have generated := put_number_generate_world generationOwned entryData base (numberScratch caller)
    (entry.generationResources resources) ⟨output,none⟩ rfl text.reverse
    caller.regs.rdi.toNat [] entryData (entry.generationInput resources) (by simp only [text,List.nil_append])
  apply eventually_trans numberMachine _ _ _ generated
  rintro ⟨⟨generatedData,pc⟩,world⟩ ⟨position,sameWorld,generation⟩
  dsimp only at position sameWorld generation
  subst pc
  subst world
  have started := put_number_output_start_world callerOwned generationOwned outputOwned caller entryData generatedData
    base stop payload text.reverse resources entry generation ⟨output,none⟩ rfl
  apply eventually_trans numberMachine _ _ _ started
  rintro ⟨⟨outputCaller,pc⟩,world⟩ ⟨position,sameWorld,start⟩
  dsimp only at position sameWorld start
  subst pc
  subst world
  have outputResources := start.outputResources resources entry generation
  have input := start.outputInput resources entry generation
  cases textEq : text with
  | nil =>
    have positive := generation.nonempty
    simp only [textEq,List.reverse_nil,List.length_nil] at positive
    omega
  | cons byte rest =>
    rw [textEq] at input
    have completed := put_number_output_loop_world outputOwned outputCaller outputCaller base outputResources
      byte rest expected payload output.stderr output input rfl (by rw [←textEq])
    apply eventually_trans numberMachine _ _ _ completed
    intro final ready
    exact NumberOutputReady.finish resources entry generation start final ready

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_world
