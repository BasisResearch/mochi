import MochiMread.TextLatinReturnMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] runsWith

theorem text_latin_return_cursor_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (origin : UInt64) (bytes pending : ByteArray) (world : ProcessWorld)
    (savedRbx savedRbp : UInt64)
    (cursor : TextLatinCursor owned caller base origin bytes bytes.size pending ⟨⟨data,base+267⟩,world⟩)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (stackOwned : ∀ offset : Nat, offset∈[16,24,32] → ∀ index, index<8 →
      owned ((caller.regs.rsp+UInt64.ofNat offset).toBitVec+BitVec.ofNat 64 index))
    (rbxWord : Mem.loadInt caller.dmem (caller.regs.rsp+16).toBitVec 8=some (savedRbx.toNat : Int))
    (rbpWord : Mem.loadInt caller.dmem (caller.regs.rsp+24).toBitVec 8=some (savedRbp.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem (caller.regs.rsp+32).toBitVec 8=some stop.toInt)
    (outside : ∀ offset : Nat, offset∈[267,271,272,273] → base+Int64.ofNat offset≠stop) :
    Eventually textMachine
      (fun final => final.cpu.pc=stop ∧
        TextLatinCursor owned
          {caller with regs := {caller.regs with
            rsp := caller.regs.rsp+16+8+8+8,rbx := savedRbx,rbp := savedRbp}}
          base origin bytes bytes.size pending final ∧ final.world=world)
      ⟨⟨data,base+267⟩,world⟩ := by
  let restored : MachineData := {caller with regs := {caller.regs with
    rsp := caller.regs.rsp+16+8+8+8,rbx := savedRbx,rbp := savedRbp}}
  let post := fun state : MachineState =>
    TextLatinCursor owned restored base origin bytes bytes.size pending ⟨state,world⟩
  have stack : data.regs.rsp=caller.regs.rsp := cursor.frame.registers.stack
  have savedRbxWord := cursor.frame.savedWord 16 (savedRbx.toNat : Int) (stackOwned 16 (by decide)) rbxWord
  have savedRbpWord := cursor.frame.savedWord 24 (savedRbp.toNat : Int) (stackOwned 24 (by decide)) rbpWord
  have callerWord := cursor.frame.savedWord 32 stop.toInt (stackOwned 32 (by decide)) returnWord
  have returned : runsWith (optionalCpuEngine textCpu) stop post 4 ⟨data,base+267⟩ := by
    apply text_latin_return_exec data base stop savedRbx savedRbp 0 post code
      savedRbxWord savedRbpWord callerWord outside
    intro current memory vectors registers
    apply runsWith_stop (optionalCpuEngine textCpu) stop post 0 ⟨current,stop⟩ rfl
    change TextLatinCursor owned restored base origin bytes bytes.size pending ⟨⟨current,stop⟩,world⟩
    refine ⟨⟨⟨rfl,vectors.trans cursor.frame.registers.vectors,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,
      ?_,?_,?_,?_,?_,?_,?_,cursor.bound,cursor.live⟩
    · simp only [registers,restored,stack]
    · simp only [registers,restored]
    · simp only [registers,restored]
    · simpa only [registers,restored] using cursor.frame.registers.r12
    · simpa only [registers,restored] using cursor.frame.registers.r13
    · simpa only [registers,restored] using cursor.frame.registers.r14
    · simpa only [registers,restored] using cursor.frame.registers.r15
    · intro address member
      rw [memory]
      exact cursor.frame.memory address member
    · simpa only [registers] using cursor.source
    · simpa only [registers] using cursor.ending
    · simpa only [registers] using cursor.buffer
    · simpa only [registers] using cursor.descriptor
    · rw [memory]
      exact cursor.pendingAt
    · rw [memory]
      exact cursor.countWord
    · rw [memory]
      exact cursor.slots
  have completed := text_cpu_block_world stop post 4 ⟨data,base+267⟩ world cursor.live returned
  apply eventually_weaken textMachine _ _ _ ?_ completed
  rintro ⟨cpu,currentWorld⟩ ⟨position,result,sameWorld⟩
  change currentWorld=world at sameWorld
  subst currentWorld
  exact ⟨position,result,rfl⟩

end Mochi.Machine.Mread
