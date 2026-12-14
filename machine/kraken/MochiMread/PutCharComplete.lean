import MochiMread.PutCharFullComplete
import MochiMmap.PrefixSafety

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The actual character destination after the optional complete flush. -/
def putCharSlot (base : Int64) (size : Nat) : BitVec 64 :=
  (base+2121216).toBitVec+BitVec.ofNat 64 (if size=65536 then 0 else size)

/-- The current buffer, protected memory and syscall environment for one character call. -/
structure PutCharResources (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (payload : ByteArray) (oldByte : Int) : Prop where
  code : BytesAt caller.dmem base.toBitVec putCharBytes
  payloadRead : BytesAt caller.dmem (base+2121216).toBitVec payload.toList
  limit : payload.size ≤ 65536
  codeOwned : ∀ index, index < putCharBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index)
  stackOwned : ∀ index, index < 8 → owned (caller.regs.rsp.toBitVec+BitVec.ofNat 64 index)
  byteDisjoint : ∀ address, owned address → address ≠ putCharSlot base payload.size
  countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
    address ≠ (base+2121184).toBitVec+BitVec.ofNat 64 index
  byteSlot : Mem.loadInt caller.dmem (putCharSlot base payload.size) 1=some oldByte
  countWord : Mem.loadInt caller.dmem (base+2121184).toBitVec 8=some (payload.size : Int)
  returnWord : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8=some stop.toInt
  outside : ∀ offset : Nat, offset < 118 → base+Int64.ofNat offset ≠ stop
  admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset ∈ [67,114] →
    ∃ input : Input OutputWorld,
      input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input

/-- Every supported buffer size completes the full machine helper and refines the original Lean put. -/
theorem put_char_complete_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64) (oldByte : Int)
    (resources : PutCharResources owned caller base stop payload oldByte) :
    Eventually outputMachine
      (PutCharResult owned caller base stop initial payload caller.regs.rdi.toUInt8)
      ⟨⟨caller,base⟩,⟨initial,none⟩⟩ := by
  by_cases full : payload.size=65536
  · apply put_char_full_world owned caller initial payload base stop oldByte
    refine ⟨resources.code,resources.payloadRead,full,resources.codeOwned,resources.stackOwned,
      ?_,resources.countDisjoint,?_,?_,resources.returnWord,resources.outside,resources.admission⟩
    · simpa only [putCharSlot,full,↓reduceIte,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using resources.byteDisjoint
    · simpa only [putCharSlot,full,↓reduceIte,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using resources.byteSlot
    · simpa only [full,show ((65536 : Nat) : Int)=65536 by rfl] using resources.countWord
  · let length : UInt64 := payload.size.toUInt64
    have size : payload.size=length.toNat := by
      symm
      apply Nat.mod_eq_of_lt
      have bound := resources.limit
      omega
    have shortBuffer : length.toNat < 65536 := by
      have bound := resources.limit
      omega
    have word : BitVec.ofNat 64 payload.size=length.toBitVec := by
      rw [size]
      simp
    have slot : putCharSlot base payload.size=(base+2121216).toBitVec+length.toBitVec := by
      simp only [putCharSlot,full,↓reduceIte,word]
    have reached := put_char_short_world owned caller base stop length oldByte payload ⟨initial,none⟩ rfl
      resources.code resources.codeOwned resources.stackOwned
      (by simpa only [slot] using resources.byteDisjoint) resources.countDisjoint (by
        intro offset member
        apply resources.outside offset
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega) shortBuffer size resources.payloadRead
      (by simpa only [slot] using resources.byteSlot)
      (by simpa only [size] using resources.countWord) resources.returnWord
    apply eventually_weaken outputMachine _ _ _ ?_ reached
    rintro final ⟨position,sameWorld,returned,vectors,count,buffer,specification⟩
    apply Or.inl
    refine ⟨position,?_,?_,⟨(length+1).toUInt8,returned⟩,vectors,payload.push caller.regs.rdi.toUInt8,?_,?_,buffer,?_⟩
    · rw [sameWorld]
    · rw [sameWorld]
    · simp only [ByteArray.size_push]
      have bound := resources.limit
      omega
    · simpa only [ByteArray.size_push] using count
    · rw [sameWorld]
      exact specification

/-- Every finite instruction and kernel prefix is safe until the proved output result. -/
theorem put_char_complete_safe (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64) (oldByte : Int)
    (resources : PutCharResources owned caller base stop payload oldByte) :
    ∀ count, safePrefix outputMachine
      (PutCharResult owned caller base stop initial payload caller.regs.rdi.toUInt8)
      count ⟨⟨caller,base⟩,⟨initial,none⟩⟩ := by
  exact eventually_safe_prefixes (put_char_complete_world owned caller initial payload base stop oldByte resources)

/-- The complete character call has an inhabited final result. -/
theorem put_char_complete_witness (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64) (oldByte : Int)
    (resources : PutCharResources owned caller base stop payload oldByte) :
    ∃ final, PutCharResult owned caller base stop initial payload caller.regs.rdi.toUInt8 final := by
  exact output_eventually_witness _ _ (put_char_complete_world owned caller initial payload base stop oldByte resources)

end Mochi.Machine.Mread.Syscall
