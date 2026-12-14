import MochiMread.NumberFullByte

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Every native numeric source byte executes its load, capacity branch and complete insertion or flush path. -/
theorem put_number_byte_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base : Int64) (resources : NumberOutputResources owned caller base) (byte : UInt8)
    (rest expected : List UInt8) (payload stderr : ByteArray) (output : OutputWorld)
    (input : NumberBufferInput owned caller base (byte::rest) payload data)
    (errorStream : output.stderr=stderr)
    (represented : output.stdout.toList++payload.toList++(byte::rest)=expected) :
    Eventually numberMachine (NumberByteResult owned caller base stderr expected rest)
      ⟨⟨data,base+155⟩,⟨output,none⟩⟩ := by
  have loaded := put_number_loaded_world owned caller data base resources byte rest payload
    ⟨output,none⟩ rfl input
  apply eventually_trans numberMachine _ _ _ loaded
  rintro ⟨⟨loaded,pc⟩,world⟩ ⟨position,sameWorld,loadedInput,character⟩
  dsimp only at position sameWorld loadedInput character
  subst pc
  subst world
  have guarded := put_number_capacity_input_world owned caller loaded base resources (byte::rest) payload
    ⟨output,none⟩ rfl loadedInput
  apply eventually_trans numberMachine _ _ _ guarded
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,sameWorld,currentInput,registers⟩
  dsimp only at position sameWorld currentInput registers
  subst world
  have currentCharacter : current.regs.r9.toBitVec.take 8=byte.toBitVec := by
    simpa only [registers] using character
  by_cases full : loaded.regs.rdx=65536
  · simp only [full,↓reduceIte] at position
    subst pc
    have fullSize : payload.size=65536 := by
      have words := congrArg UInt64.toNat full
      rw [loadedInput.countRegister] at words
      simpa only [show (65536 : UInt64).toNat=65536 by decide] using words
    exact put_number_full_byte_world owned caller current base resources byte rest expected payload stderr output
      currentInput fullSize currentCharacter errorStream represented
  · simp only [full,↓reduceIte] at position
    subst pc
    have short : payload.size < 65536 := by
      have capacity := loadedInput.capacity
      have different : payload.size ≠ 65536 := by
        intro same
        apply full
        apply UInt64.toNat_inj.mp
        rw [loadedInput.countRegister,same]
        decide
      omega
    exact put_number_short_byte_world owned caller current base resources byte rest expected payload stderr output
      currentInput short currentCharacter errorStream represented

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_byte_world
