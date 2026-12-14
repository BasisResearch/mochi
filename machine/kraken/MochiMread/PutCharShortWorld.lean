import MochiMread.PutCharFrame
import MochiMread.FlushComplete

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Deferred buffered output extends the unchanged Lean put action by one byte. -/
theorem put_char_buffered_spec (output payload : ByteArray) (byte : UInt8) :
    (Mochi.Disk.R2.Read.put ⟨#[byte]⟩).run (output++payload)=
      (Except.ok (),output++payload.push byte) := by
  apply flush_put_spec
  simp [Mochi.Impl.BA.toList_data,ByteArray.toList_data_append,ByteArray.data_push,List.append_assoc]

/-- The complete nonfull-buffer call refines one logical output byte with an exact physical buffer. -/
theorem put_char_short_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (length : UInt64) (oldByte : Int) (payload : ByteArray) (world : ProcessWorld)
    (live : world.status=none)
    (code : BytesAt caller.dmem base.toBitVec putCharBytes)
    (codeOwned : ∀ index, index < putCharBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (caller.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121216).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121184).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat, offset ∈ [0,7,10,17,19,23,30,34,41] → base+.ofNat offset ≠ stop)
    (shortBuffer : length.toNat < 65536) (size : payload.size=length.toNat)
    (payloadRead : BytesAt caller.dmem (base+2121216).toBitVec payload.toList)
    (byteSlot : Mem.loadInt caller.dmem ((base+2121216).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt caller.dmem (base+2121184).toBitVec 8=some (length.toNat : Int))
    (returnWord : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8=some stop.toInt) :
    Eventually outputMachine (fun final =>
      final.cpu.pc=stop ∧ final.world=world ∧
      ByteReturn owned caller (length+1).toUInt8 final.cpu ∧ final.cpu.data.zmms=caller.zmms ∧
      Mem.loadInt final.cpu.data.dmem (base+2121184).toBitVec 8=some ((payload.size+1 : Nat) : Int) ∧
      BytesAt final.cpu.data.dmem (base+2121216).toBitVec (payload.push caller.regs.rdi.toUInt8).toList ∧
      (Mochi.Disk.R2.Read.put ⟨#[caller.regs.rdi.toUInt8]⟩).run (world.output.stdout++payload)=
        (Except.ok (),world.output.stdout++payload.push caller.regs.rdi.toUInt8))
      ⟨⟨caller,base⟩,world⟩ := by
  have slotsDisjoint : ∀ index, index < 8 →
      (base+2121184).toBitVec+BitVec.ofNat 64 index ≠ (base+2121216).toBitVec+length.toBitVec := by
    intro index bounded
    have word : length.toBitVec=BitVec.ofNat 64 length.toNat := by simp
    rw [word]
    exact put_char_counter_disjoint base length.toNat index shortBuffer bounded
  have completed := put_char_short_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor owned caller base stop length oldByte
    code codeOwned stackOwned byteDisjoint countDisjoint slotsDisjoint outside shortBuffer byteSlot countSlot returnWord
  have reached := runsWith_output_world stop _ 9 ⟨caller,base⟩ world live completed
  apply eventually_weaken outputMachine _ _ _ ?_ reached
  rintro final ⟨position,returned,sameWorld⟩
  change U8Result {caller with dmem := putCharMemory caller.dmem base length caller.regs.rdi.toUInt8}
    (length+1) final.cpu at returned
  have frame : WordFrame caller caller := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have result := put_char_return_frame owned caller caller base length caller.regs.rdi.toUInt8 final.cpu frame returned
    byteDisjoint countDisjoint
  refine ⟨position,sameWorld,result.1,result.2,?_,?_,put_char_buffered_spec _ _ _⟩
  · rw [returned.2.1,size]
    exact put_char_count_word caller.dmem base length caller.regs.rdi.toUInt8 shortBuffer
  · rw [returned.2.1]
    exact put_char_append_array caller.dmem base length payload caller.regs.rdi.toUInt8 shortBuffer size payloadRead

end Mochi.Machine.Mread.Syscall
