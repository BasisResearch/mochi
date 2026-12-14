import MochiMread.StringFullByte

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- The actual capacity guard and both output paths consume exactly one current source byte. -/
theorem put_string_byte_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (byte : UInt8) (rest expected : List UInt8) (payload stderr : ByteArray) (output : OutputWorld)
    (input : StringLoopInput owned caller base (byte::rest) payload data)
    (errorStream : output.stderr=stderr)
    (represented : output.stdout.toList++payload.toList++(byte::rest)=expected) :
    Eventually stringMachine (StringByteResult owned caller base stderr expected rest)
      ⟨⟨data,base+79⟩,⟨output,none⟩⟩ := by
  have reached := put_string_capacity_input_world owned caller data base stop resources (byte::rest)
    payload ⟨output,none⟩ rfl input
  apply eventually_trans stringMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,currentInput,registers,sameWorld⟩
  change world=⟨output,none⟩ at sameWorld
  subst world
  change pc=base+(if data.regs.rdx=65536 then 88 else 48) at position
  by_cases full : data.regs.rdx=65536
  · simp only [full,↓reduceIte] at position
    subst pc
    have fullPayload : payload.size=65536 := by
      rw [←input.count,full]
      decide
    exact put_string_full_byte_world owned caller current base stop resources byte rest expected payload stderr output
      currentInput fullPayload errorStream represented
  · simp only [full,↓reduceIte] at position
    subst pc
    have shortBuffer : payload.size < 65536 := by
      have bound := input.pending.bound
      have different : payload.size ≠ 65536 := by
        intro equal
        apply full
        apply UInt64.toNat_inj.mp
        simpa only [show (65536 : UInt64).toNat=65536 by decide,equal] using input.count
      omega
    exact put_string_short_byte_world owned caller current base stop resources byte rest expected payload stderr output
      currentInput shortBuffer errorStream represented

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_byte_world
