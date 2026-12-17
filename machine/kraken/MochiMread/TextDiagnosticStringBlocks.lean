import MochiMread.TextStringCpuBridge

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_put_string_capacity_world (data : MachineData) (base : Int64)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+(if data.regs.rdx=65536 then 88 else 48) ∧
        WordFrame data final.cpu.data ∧ final.cpu.data.regs=data.regs ∧ final.world=world)
      ⟨⟨data,base+79⟩,world⟩ := by
  let target := base+(if data.regs.rdx=65536 then 88 else 48)
  let post := fun state : MachineState => WordFrame data state.data ∧ state.data.regs=data.regs
  have completed : runsWith (optionalCpuEngine stringCpu) target post 2 ⟨data,base+79⟩ := by
    apply put_string_capacity_exec (optionalCpuEngine stringCpu) string_scalar_executor data base target
      0 post code (by
        by_cases full : data.regs.rdx=65536
        · simp only [target,full,↓reduceIte]
          exact ⟨relative_pc_ne base 79 88 (by decide) (by decide) (by decide),
            relative_pc_ne base 86 88 (by decide) (by decide) (by decide)⟩
        · simp only [target,full,↓reduceIte]
          exact ⟨relative_pc_ne base 79 48 (by decide) (by decide) (by decide),
            relative_pc_ne base 86 48 (by decide) (by decide) (by decide)⟩)
    intro current memory vectors registers
    simp only [target,runsWith,↓reduceIte]
    exact ⟨⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
      by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩,registers⟩
  have reached := text_string_cpu_block_world target post 2 ⟨data,base+79⟩ world live completed
  apply eventually_weaken textMachine _ _ _ ?_ reached
  rintro final ⟨position,⟨frame,registers⟩,sameWorld⟩
  exact ⟨position,frame,registers,sameWorld⟩

theorem text_put_string_tail_world (data : MachineData) (base : Int64) (byte : UInt8)
    (world : ProcessWorld) (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+(if byte=0 then 128 else 79) ∧
        final.cpu.data.dmem=data.dmem ∧ final.cpu.data.zmms=data.zmms ∧
        final.cpu.data.regs=data.regs ∧ final.world=world) ⟨⟨data,base+74⟩,world⟩ := by
  let target := base+(if byte=0 then 128 else 79)
  let post := fun state : MachineState => state.data.dmem=data.dmem ∧
    state.data.zmms=data.zmms ∧ state.data.regs=data.regs
  have completed : runsWith (optionalCpuEngine stringCpu) target post 2 ⟨data,base+74⟩ := by
    rw [string_cpu_eq]
    apply put_string_tail_branch_exec data base target byte 0 post code (by
      by_cases zero : byte=0
      · simp only [target,zero,↓reduceIte]
        exact ⟨relative_pc_ne base 74 128 (by decide) (by decide) (by decide),
          relative_pc_ne base 77 128 (by decide) (by decide) (by decide)⟩
      · simp only [target,zero,↓reduceIte]
        exact ⟨relative_pc_ne base 74 79 (by decide) (by decide) (by decide),
          relative_pc_ne base 77 79 (by decide) (by decide) (by decide)⟩) character
    intro current memory vectors registers
    simp only [target,runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := text_string_cpu_block_world target post 2 ⟨data,base+74⟩ world live completed
  apply eventually_weaken textMachine _ _ _ ?_ reached
  rintro final ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  exact ⟨position,memory,vectors,registers,sameWorld⟩

theorem text_put_string_insert_world (owned : BitVec 64 → Prop) (data : MachineData) (base : Int64)
    (length : UInt64) (byte nextByte : UInt8) (oldByte oldCount : Int) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (codeOwned : ∀ index, index < putStringBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned (data.regs.r8+1).toBitVec)
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121648).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121616).toBitVec+BitVec.ofNat 64 index)
    (shortBuffer : length.toNat < 65536) (countRegister : data.regs.rdx=length)
    (bufferRegister : data.regs.r10=UInt64.ofBitVec (base+2121648).toBitVec)
    (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121648).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121616).toBitVec 8=some oldCount)
    (nextSlot : Mem.loadInt data.dmem (data.regs.r8+1).toBitVec 1=some (nextByte.toNat : Int)) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+74 ∧ StringInserted owned data base length byte nextByte final.cpu ∧
        final.world=world) ⟨⟨data,base+48⟩,world⟩ := by
  apply text_string_cpu_block_world (base+74) (StringInserted owned data base length byte nextByte) 6 _ world live
  apply put_string_insert_exec (optionalCpuEngine stringCpu) string_scalar_executor owned data base (base+74)
    length byte nextByte oldByte oldCount 0 _ code codeOwned sourceOwned byteDisjoint countDisjoint (by
      intro offset member
      have small : offset < 74 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      exact relative_pc_ne base offset 74 (by omega) (by decide) (by omega))
    shortBuffer countRegister bufferRegister character byteSlot countSlot nextSlot
  intro current memory vectors registers kept
  simp only [runsWith,↓reduceIte]
  exact ⟨memory,vectors,registers,kept⟩

theorem text_put_string_capacity_input_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (text : List UInt8) (payload : ByteArray) (world : ProcessWorld) (live : world.status=none)
    (input : StringLoopInput owned caller base text payload data) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+(if data.regs.rdx=65536 then 88 else 48) ∧
        StringLoopInput owned caller base text payload final.cpu.data ∧
        final.cpu.data.regs=data.regs ∧ final.world=world) ⟨⟨data,base+79⟩,world⟩ := by
  have reached := text_put_string_capacity_world data base world live (resources.currentCode input.pending.frame)
  apply eventually_weaken textMachine _ _ _ ?_ reached
  rintro final ⟨position,frame,registers,sameWorld⟩
  exact ⟨position,input.readOnly frame registers,registers,sameWorld⟩

theorem text_put_string_tail_input_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (text : List UInt8) (payload : ByteArray) (world : ProcessWorld) (live : world.status=none)
    (input : StringLoopInput owned caller base text payload data) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+(if text.headD 0=0 then 128 else 79) ∧
        StringLoopInput owned caller base text payload final.cpu.data ∧ final.world=world)
      ⟨⟨data,base+74⟩,world⟩ := by
  have reached := text_put_string_tail_world data base (text.headD 0) world live
    (resources.currentCode input.pending.frame) input.character
  apply eventually_weaken textMachine _ _ _ ?_ reached
  rintro final ⟨position,memory,vectors,registers,sameWorld⟩
  have frame : WordFrame data final.cpu.data :=
    ⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
      by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
  exact ⟨position,input.readOnly frame registers,sameWorld⟩

theorem text_error_string_short_byte_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (byte : UInt8) (rest : List UInt8) (payload : ByteArray) (world : ProcessWorld)
    (live : world.status=none)
    (input : StringLoopInput owned caller base (byte::rest) payload data)
    (shortBuffer : payload.size < 65536) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+74 ∧
        StringLoopInput owned caller base rest (payload.push byte) final.cpu.data ∧ final.world=world)
      ⟨⟨data,base+48⟩,world⟩ := by
  have shortNative : data.regs.rdx.toNat < 65536 := by rw [input.count]; exact shortBuffer
  obtain ⟨oldByte,byteSlot⟩ := put_string_mapped_slot data.dmem base data.regs.rdx shortNative input.pending.mapped
  have source : BytesAt data.dmem data.regs.r8.toBitVec (byte::(rest++[0])) := by
    simpa only [List.cons_append] using input.source
  have sourceOwned : ∀ index, index < (byte::(rest++[0])).length →
      owned (data.regs.r8.toBitVec+BitVec.ofNat 64 index) := by
    simpa only [List.cons_append] using input.sourceOwned
  have nextOwned : owned (data.regs.r8+1).toBitVec := by
    exact sourceOwned 1 (by simp)
  have byteDisjoint : ∀ address, owned address →
      address ≠ (base+2121648).toBitVec+data.regs.rdx.toBitVec := by
    intro address member
    have bits : data.regs.rdx.toBitVec=BitVec.ofNat 64 data.regs.rdx.toNat := by simp
    rw [bits]
    exact resources.bufferDisjoint address member data.regs.rdx.toNat shortNative
  have reached := text_put_string_insert_world owned data base data.regs.rdx byte (rest.headD 0)
    oldByte (payload.size : Int) world live (resources.currentCode input.pending.frame)
    resources.codeOwned nextOwned byteDisjoint resources.countDisjoint shortNative rfl input.buffer
    (by simpa only [List.headD_cons] using input.character) byteSlot input.pending.count
    (put_string_source_next data.dmem data.regs.r8 byte rest source)
  apply eventually_weaken textMachine _ _ _ ?_ reached
  rintro final ⟨position,inserted,sameWorld⟩
  have nextInput := put_string_inserted_input owned caller data base payload payload data.regs.rdx byte rest
    final.cpu input.pending shortNative input.count.symm input.pending.readable source sourceOwned
    input.descriptor input.buffer inserted
  exact ⟨position,nextInput,sameWorld⟩

theorem text_error_string_byte_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (byte : UInt8) (rest : List UInt8) (payload : ByteArray) (world : ProcessWorld)
    (live : world.status=none)
    (input : StringLoopInput owned caller base (byte::rest) payload data)
    (shortBuffer : payload.size < 65536) :
    Eventually textMachine
      (fun final => final.cpu.pc=base+74 ∧
        StringLoopInput owned caller base rest (payload.push byte) final.cpu.data ∧ final.world=world)
      ⟨⟨data,base+79⟩,world⟩ := by
  have full : data.regs.rdx≠65536 := by
    intro equal
    have count := input.count
    rw [equal] at count
    change 65536=payload.size at count
    omega
  have reached := text_put_string_capacity_input_world owned caller data base stop resources (byte::rest)
    payload world live input
  apply eventually_trans textMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,currentInput,registers,sameWorld⟩
  change pc=base+(if data.regs.rdx=65536 then 88 else 48) at position
  simp only [full,↓reduceIte] at position
  subst pc
  change currentWorld=world at sameWorld
  subst currentWorld
  exact text_error_string_short_byte_world owned caller current base stop resources byte rest payload world live
    currentInput shortBuffer

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_put_string_capacity_world
#print axioms Mochi.Machine.Mread.text_put_string_tail_world
#print axioms Mochi.Machine.Mread.text_put_string_insert_world
#print axioms Mochi.Machine.Mread.text_put_string_capacity_input_world
#print axioms Mochi.Machine.Mread.text_put_string_tail_input_world
#print axioms Mochi.Machine.Mread.text_error_string_short_byte_world
#print axioms Mochi.Machine.Mread.text_error_string_byte_world
